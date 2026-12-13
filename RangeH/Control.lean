import RangeH.Search
import RangeH.Path

namespace RangeH
open Tm Guard

/-- The term at index n need not be closed. Every closed term must occur. -/
structure Listing where
  term : Nat → Tm
  covers : ∀ x, Closed x → ∃ n, term n = x

/-- 'tape' is a term with one free variable. 'watch' stores earlier
challenges for which the left branch predicted divergence. -/
structure Config where
  index : Nat
  tape : Tm
  watch : List Tm

namespace Config

def root : Config := ⟨0,v 0,[]⟩
def challenge (c : Config) (e : Listing) := ap (lam c.tape) (e.term c.index)

def left (c : Config) (e : Listing) : Config :=
  ⟨c.index+1,ap c.tape ident,c.challenge e :: c.watch.map pass⟩

def right (c : Config) (k : Nat) : Config :=
  ⟨c.index+1,block k c.tape,c.watch.map pass⟩

def Live (c : Config) := ∀ t, t ∈ c.watch → ¬ Sol t
def Ready (c : Config) := ∀ t, t ∈ c.watch → ¬ Hnf t

theorem Live.ready {c} (h : Live c) : Ready c := fun t m n => h t m n.sol

theorem Live.mapped {c} (h : Live c) : ∀ t, t ∈ c.watch.map pass → ¬ Sol t := by
  intro t m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact fun s => h x hx ((solPass x).mp s)

theorem Live.leftStep {c e} (h : Live c) (u : ¬ Sol (c.challenge e)) : Live (c.left e) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|k
  · exact u
  · exact h.mapped t k

theorem Live.rightStep {c} (h : Live c) (k) : Live (c.right k) := h.mapped

theorem manySub (s : Env) {x} (h : Closed x) (n t) :
    sub s (many x n t) = many x n (sub s t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [many,ih,sub,h.fixed,many]

theorem blockSub (s : Env) (k t) : sub s (block k t) = block k (sub s t) := by
  unfold block
  rw [manySub s ci,manySub s co,sub,(padClosed _).fixed]

theorem leftInst (c : Config) (e : Listing) (x) :
    inst (c.left e).tape x = ap (inst c.tape x) ident := by
  change ap _ (sub _ ident) = _
  rw [ci.fixed]

theorem rightInst (c : Config) (k x) :
    inst (c.right k).tape x = block k (inst c.tape x) := blockSub _ _ _

end Config

/-- Exact local specification of the two transitions. No claim about the
next state is needed when the action drops the payload. -/
structure Wiring (e : Listing) where
  node : Config → Tm
  start : Closed (node Config.root)
  stop : ∀ c, ¬ c.Ready → ∀ i x, H (ap (act (node c) i) x) bot
  skipNext : ∀ c, c.Ready → H (next (node c) false) (node (c.left e))
  skipAct : ∀ c, c.Ready → ∀ x, H (ap (act (node c) false) x) (ap x ident)
  hitNext : ∀ c, c.Ready → ∀ k, Found (c.challenge e) k →
    H (next (node c) true) (node (c.right k))
  hitAct : ∀ c, c.Ready → ∀ k, Found (c.challenge e) k →
    ∀ x, H (ap (act (node c) true) x) (block k x)
  miss : ∀ c, c.Ready → ¬ Sol (c.challenge e) → ∀ x, H (ap (act (node c) true) x) bot

namespace Wiring
variable {e : Listing} (w : Wiring e)

/-- A detected bad prediction erases both arguments after one unfolding. -/
theorem cut {s} (h : ∀ i x, H (ap (act s i) x) bot) (x y) :
    H (tree s x) (tree s y) := by
  have z (i) : H (child s x i) (child s y i) :=
    treeCongr (.refl _) ((h i x).trans (h i y).symm)
  exact (unfoldTree _ _).eqH.trans
    ((boxCongr (z false) (z true)).trans (unfoldTree _ _).eqH.symm)

/-- A previous challenge with a head form after n passes cuts *both*
children within a uniform finite bound. No infinite tree equality is used. -/
theorem doomed (n) {c : Config} {t} (m : t ∈ c.watch) (u : Hnf (passes n t)) (x y) :
    H (tree (w.node c) x) (tree (w.node c) y) := by
  induction n generalizing c t x y with
  | zero => exact cut (w.stop c (fun h => h t m u)) x y
  | succ n ih =>
    by_cases g : c.Ready
    · have mt := List.mem_map_of_mem (f := pass) m
      have l : H (child (w.node c) x false) (child (w.node c) y false) := by
        refine (treeCongr (w.skipNext c g) (.refl _)).trans
          (H.trans ?_ (treeCongr (w.skipNext c g).symm (.refl _)))
        exact ih (c := c.left e) (t := pass t) (List.mem_cons_of_mem _ mt) u _ _
      have r : H (child (w.node c) x true) (child (w.node c) y true) := by
        by_cases ok : Sol (c.challenge e)
        · obtain ⟨k,hk⟩ := ok.found
          refine (treeCongr (w.hitNext c g k hk) (.refl _)).trans
            (H.trans ?_ (treeCongr (w.hitNext c g k hk).symm (.refl _)))
          exact ih (c := c.right k) (t := pass t) mt u _ _
        · exact treeCongr (.refl _) ((w.miss c g ok x).trans (w.miss c g ok y).symm)
      exact (unfoldTree _ _).eqH.trans ((boxCongr l r).trans (unfoldTree _ _).eqH.symm)
    · exact cut (w.stop c g) x y

theorem leftDoomed (c : Config) (h : c.Live) (u : Sol (c.challenge e)) (x y) :
    H (child (w.node c) x false) (child (w.node c) y false) := by
  obtain ⟨n,g⟩ := u.eventually
  refine (treeCongr (w.skipNext c h.ready) (.refl _)).trans
    (H.trans ?_ (treeCongr (w.skipNext c h.ready).symm (.refl _)))
  exact w.doomed n (c := c.left e) (t := c.challenge e) (List.mem_cons_self) g _ _

/-- Classical case analysis chooses a branch in the *proof*. The
object-language program unfolds both, without a solvability oracle. -/
def Move (e : Listing) (c : Config) (i : Bool) (d : Config) : Prop :=
  (i = false ∧ ¬ Sol (c.challenge e) ∧ d = c.left e) ∨
  (i = true ∧ Sol (c.challenge e) ∧ ∃ k, Found (c.challenge e) k ∧ d = c.right k)

theorem canMove (e : Listing) (c : Config) : ∃ z : Bool × Config, Move e c z.1 z.2 := by
  by_cases h : Sol (c.challenge e)
  · obtain ⟨k,r⟩ := h.found
    exact ⟨(true,c.right k),.inr ⟨rfl,h,k,r,rfl⟩⟩
  · exact ⟨(false,c.left e),.inl ⟨rfl,h,rfl⟩⟩

noncomputable def choice (e : Listing) (c : Config) := Classical.choose (canMove e c)
noncomputable def atDepth (e : Listing) : Nat → Config
  | 0 => Config.root
  | n+1 => (choice e (atDepth e n)).2
noncomputable def dir (e : Listing) (n : Nat) := (choice e (atDepth e n)).1

theorem move (e : Listing) (n : Nat) :
    Move e (atDepth e n) (dir e n) (atDepth e (n+1)) :=
  Classical.choose_spec (canMove e (atDepth e n))

theorem live (e : Listing) (n : Nat) : (atDepth e n).Live := by
  induction n with
  | zero => intro t m; cases m
  | succ n ih =>
    rcases move e n with ⟨_,u,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h]; exact ih.leftStep u
    · rw [h]; exact ih.rightStep k

theorem index (e : Listing) (n : Nat) : (atDepth e n).index = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,_,_,h⟩ <;> rw [h] <;> exact congrArg Nat.succ ih

noncomputable def trail : Trail where
  state n := w.node (atDepth e n)
  bit := dir e
  closed := w.start
  advance n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,h⟩ | ⟨b,_,k,r,h⟩
    · rw [b,h]; exact w.skipNext _ g
    · rw [b,h]; exact w.hitNext _ g k r
  keep n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,_⟩ | ⟨b,_,k,r,_⟩
    · rw [b]; exact (w.skipAct _ g _).trans (H.beta (v 0) ident)
    · rw [b]; exact (w.hitAct _ g k r _).trans (blockI k)
  kill n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,_⟩ | ⟨b,_,k,r,_⟩
    · rw [b]; exact (w.skipAct _ g _).trans (H.botApp _)
    · rw [b]; exact (w.hitAct _ g k r _).trans (blockBot k)
  off n x y := by
    have g := live e n
    rcases move e n with ⟨b,u,_⟩ | ⟨b,u,_,_,_⟩
    · rw [b]
      exact treeCongr (.refl _) ((w.miss _ g.ready u x).trans (w.miss _ g.ready u y).symm)
    · rw [b]; exact w.leftDoomed _ g u x y

theorem carryEq (x n) : H (w.trail.carry x n) (inst (atDepth e n).tape x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have g := (live e n).ready
    change H (ap (act (w.node (atDepth e n)) (dir e n)) (w.trail.carry x n)) _
    rcases move e n with ⟨b,_,h⟩ | ⟨b,_,k,r,h⟩
    · rw [b,h,Config.leftInst]
      exact (w.skipAct _ g _).trans (.app ih (.refl _))
    · rw [b,h,Config.rightInst]
      exact (w.hitAct _ g k r _).trans (blockCongr ih k)

theorem tapeClosed {x} (hx : Closed x) (e : Listing) (n) : Closed (inst (atDepth e n).tape x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h,Config.leftInst]; exact ⟨ih,ci⟩
    · rw [h,Config.rightInst]; exact blockClosed ih k

theorem tapeBound (e : Listing) (n) : Bdd 1 (atDepth e n).tape := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    have widen {t} (h : Closed t) : Bdd 1 t := by
      rw [← h.weak Nat.succ]
      exact h.mapRen (r := Nat.succ) (fun i hi => by omega)
    have manyB {x t} (hx : Closed x) (ht : Bdd 1 t) (m) : Bdd 1 (many x m t) := by
      induction m generalizing t with
      | zero => exact ht
      | succ _ j => exact j ⟨ht,widen hx⟩
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h]; exact ⟨ih,widen ci⟩
    · rw [h]; exact manyB ci (manyB co (t := ap _ _) ⟨ih,widen (padClosed k)⟩ k) k

/-- At the index of the given closed input, divergence yields bottom
already. Otherwise the next test captures the input. -/
theorem complete : w.trail.Complete := by
  intro x hx
  obtain ⟨n,hn⟩ := e.covers x hx
  have eq : (atDepth e n).challenge e = ap (lam (atDepth e n).tape) x := by
    rw [Config.challenge,index,hn]
  have a : H ((atDepth e n).challenge e) (inst (atDepth e n).tape x) := by
    rw [eq]; exact .beta _ _
  rcases move e n with ⟨_,u,_⟩ | ⟨_,_,k,r,h⟩
  · exact ⟨n,.inr ((w.carryEq x n).trans (a.symm.trans (H.toBot u)))⟩
  · have cl : Closed ((atDepth e n).challenge e) := by
      rw [eq]; exact ⟨tapeBound e n,hx⟩
    refine ⟨n+1,(r.result cl).back ((w.carryEq x (n+1)).trans ?_)⟩
    rw [h,Config.rightInst]
    exact blockCongr a.symm k

end Wiring
end RangeH
