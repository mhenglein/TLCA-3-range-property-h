import RangeH.Theory
/- A guarded binary tree generator. The state returns the two child
states and the two functions to apply to the carried argument. The
unfolding equation alone would be insufficient to prove separation. -/
namespace RangeH
open Tm

namespace Guard

def pick : Bool → Tm
  | false => lam (lam (v 1))
  | true => lam (lam (v 0))

def next (s : Tm) (i : Bool) := ap (ap s (pick false)) (pick i)
def act (s : Tm) (i : Bool) := ap (ap s (pick true)) (pick i)

def box (x y : Tm) := lam (ap (ap (v 0) (wk x)) (wk y))

def body (r s x : Tm) : Tm :=
  box (ap (ap (ap r r) (next s false)) (ap (act s false) x))
      (ap (ap (ap r r) (next s true)) (ap (act s true) x))

def drive := lam (lam (lam (body (v 2) (v 1) (v 0))))
def tree (s x : Tm) := ap (ap (ap drive drive) s) x

theorem driveClosed : Closed drive := by simp [Closed, drive, body, next, act, box, wk, ren, inc, pick, Bdd]
theorem pickClosed (i) : Closed (pick i) := by cases i <;> simp [Closed, pick, Bdd]

theorem nextClosed {s} (h : Closed s) (i) : Closed (next s i) :=
  ⟨⟨h,pickClosed _⟩,pickClosed _⟩
theorem actClosed {s} (h : Closed s) (i) : Closed (act s i) :=
  ⟨⟨h,pickClosed _⟩,pickClosed _⟩
theorem treeClosed {s x} (h : Closed s) (k : Closed x) : Closed (tree s x) :=
  ⟨⟨⟨driveClosed,driveClosed⟩,h⟩,k⟩

theorem subBody (r s x) (e : Env) :
    sub e (body r s x) = body (sub e r) (sub e s) (sub e x) := by
  simp only [body, box, sub, sub_wk, next, act, (pickClosed _).fixed]
  rfl

def stage := lam (lam (body drive (v 1) (v 0)))
def leaf (s : Tm) := body drive (wk s) (v 0)

theorem start : Red (ap drive drive) stage := by
  exact Red.beta _ _

theorem stageStep (s) : Red (ap stage s) (lam (leaf s)) := by
  exact Red.beta _ _

theorem leafStep (s x) : inst (leaf s) x = body drive s x := by
  unfold leaf inst
  rw [subBody, driveClosed.fixed]
  exact congrArg (fun y => body drive y x) (inst_wk s x)

theorem unfoldTree (s x) :
    Red (tree s x)
      (box (tree (next s false) (ap (act s false) x))
           (tree (next s true) (ap (act s true) x))) := by
  refine ((start.ap (.refl s) |>.trans (stageStep s)).ap (.refl x)).trans ?_
  have p := Red.beta (leaf s) x
  rw [leafStep] at p
  exact p

theorem boxSol (x y) : Sol (box x y) :=
  .under (.app (.app (.var 0 _)))

theorem treeSol (s x) : Sol (tree s x) :=
  (boxSol _ _).back (unfoldTree s x)

theorem boxCongr {a b c d} (p : H a c) (q : H b d) : H (box a b) (box c d) :=
  .abs (.app (.app (.refl _) (p.mapRen Nat.succ)) (q.mapRen Nat.succ))

theorem treeCongr {s t x y} (p : H s t) (q : H x y) : H (tree s x) (tree t y) :=
  .app (.app (.refl _) p) q

theorem splitApp {f x t} (r : Red (ap f x) t) :
    (∃ f' x', t = ap f' x' ∧ Red f f' ∧ Red x x') ∨
    (∃ b, Red f (lam b) ∧ Red (inst b x) t) := by
  generalize ht : ap f x = a at r
  induction r generalizing f x with
  | refl => exact .inl ⟨_,_,ht.symm,.refl _,.refl _⟩
  | step p _ ih =>
    subst_vars
    cases p with
    | ap h k =>
      rcases ih rfl with ⟨u,v,e,g,j⟩ | ⟨b,g,j⟩
      · exact .inl ⟨u,v,e,.step h g,.step k j⟩
      · right
        refine ⟨b,.step h g,Red.trans ?_ j⟩
        apply (Red.refl b).mapSub
        intro i
        cases i with
        | zero => exact k.red
        | succ i => exact .refl _
    | beta h k =>
      right
      refine ⟨_,.refl _,Red.trans ?_ (by assumption)⟩
      apply h.red.mapSub
      intro i
      cases i with
      | zero => exact k.red
      | succ i => exact .refl _

theorem splitLam {b t} (r : Red (lam b) t) : ∃ c, t = lam c ∧ Red b c := by
  generalize ht : lam b = a at r
  induction r generalizing b with
  | refl => exact ⟨_,ht.symm,.refl _⟩
  | step p _ ih =>
    subst_vars
    cases p with
    | lam h =>
      obtain ⟨c,e,k⟩ := ih rfl
      exact ⟨c,e,.step h k⟩

theorem contract {b c x} (r : Red (lam b) (lam c)) : Red (inst b x) (inst c x) := by
  obtain ⟨_,e,k⟩ := splitLam r
  cases e
  exact k.mapSub (s := push x v) (r := push x v) (fun _ => .refl _)

theorem forceLam {f b x c} (h : ∀ t, Red f (lam t) → Red (lam b) (lam t))
    (r : Red (ap f x) (lam c)) : Red (inst b x) (lam c) := by
  rcases splitApp r with ⟨_,_,e,_⟩ | ⟨t,p,q⟩
  · cases e
  · exact (contract (h t p)).trans q

theorem stageOnly (t) (p : Red (ap drive drive) (lam t)) : Red stage (lam t) :=
  forceLam (f := drive) (b := lam (lam (body (v 2) (v 1) (v 0)))) (fun _ k => k) p

theorem leafOnly (s t) (p : Red (ap (ap drive drive) s) (lam t)) :
    Red (lam (leaf s)) (lam t) :=
  forceLam (b := lam (body drive (v 1) (v 0))) stageOnly p

/-- Before the payload is consumed it is the last argument. Afterwards
the term is a reduct of the displayed pair of children. -/
theorem treeCases {s x t} (p : Red (tree s x) t) :
    (∃ f y, t = ap f y ∧ Red x y) ∨ Red (body drive s x) t := by
  rcases splitApp p with ⟨f,y,e,_,q⟩ | ⟨b,r,k⟩
  · exact .inl ⟨f,y,e,q⟩
  · right
    rw [← leafStep]
    exact (contract (leafOnly s b r)).trans k


def raw (a b) := lam (ap (ap (v 0) a) b)

theorem rawInv {a b t} (p : Red (raw a b) t) :
    ∃ u w, t = raw u w ∧ Red a u ∧ Red b w := by
  generalize ht : raw a b = m at p
  induction p generalizing a b with
  | refl => exact ⟨_,_,ht.symm,.refl _,.refl _⟩
  | step p _ ih =>
    subst_vars
    cases p with
    | lam g =>
      cases g with
      | ap h k =>
        cases h with
        | ap j z =>
          cases j
          obtain ⟨u,w,e,r,s⟩ := ih rfl
          exact ⟨u,w,e,.step z r,.step k s⟩

theorem boxInv {a b t} (ha : Closed a) (hb : Closed b) (p : Red (box a b) t) :
    ∃ u w, t = raw u w ∧ Red a u ∧ Red b w := by
  unfold box wk at p
  rw [ha.weak,hb.weak] at p
  exact rawInv p

theorem rawTwin {a b c d} (p : Twin (raw a b) (raw c d)) : Twin a c ∧ Twin b d := by
  cases p with
  | erase h _ => exact (h (.under (.app (.app (.var 0 _))))).elim
  | abs p =>
    cases p with
    | erase h _ => exact (h (.app (.app (.var 0 _)))).elim
    | app p q =>
      cases p with
      | erase h _ => exact (h (.app (.var 0 _))).elim
      | app _ k => exact ⟨k,q⟩

def child (s x : Tm) (i : Bool) := tree (next s i) (ap (act s i) x)

theorem childClosed {s x} (hs : Closed s) (hx : Closed x) (i) : Closed (child s x i) :=
  treeClosed (nextClosed hs i) ⟨actClosed hs i,hx⟩

theorem viewTree {s x u} (hs : Closed s) (hx : Closed x) (p : Red (tree s x) u) :
    (∃ f y, u = ap f y ∧ Red x y) ∨
    (∃ a b, u = raw a b ∧ Red (child s x false) a ∧ Red (child s x true) b) := by
  rcases treeCases p with h | h
  · exact .inl h
  · exact .inr (boxInv (childClosed hs hx false) (childClosed hs hx true) h)

/-- A path uses the actual state and action terms, without normalizing.
   In particular the right branch of a failed search is allowed to diverge. -/
def walk (s x : Tm) : List Bool → Tm
  | [] => x
  | i::is => walk (next s i) (ap (act s i) x) is

def depth : Tm → Nat
  | v _ => 0
  | lam b => depth b + 1
  | ap f a => depth f + depth a + 1

theorem traceAux {s x y a b} (hs : Closed s) (hx : Closed x) (hy : Closed y)
    (r : Red (tree s x) a) (t : Red (tree s y) b) (p : Twin a b)
    (path : Nat → Bool) (n : Nat) (bound : depth a < n) :
    ∃ k, H (walk s x (List.ofFn (fun i : Fin k => path i.val)))
           (walk s y (List.ofFn (fun i : Fin k => path i.val))) := by
  induction n generalizing s x y a b path with
  | zero => omega
  | succ n ih =>
    have h := (treeSol s x).fwd r
    rcases viewTree hs hx r with ⟨f,u,rfl,ru⟩ | ⟨a₀,a₁,rfl,r₀,r₁⟩ <;>
      rcases viewTree hs hy t with ⟨g,v',rfl,tv⟩ | ⟨b₀,b₁,rfl,t₀,t₁⟩
    · cases p with
      | erase e _ => exact (e h).elim
      | app _ k =>
        refine ⟨0,?_⟩
        simpa [walk] using (Join.eqH (a := x) (b := y) ⟨_,_,ru,tv,k⟩)
    · cases p with | erase e _ => exact (e h).elim
    · cases p with | erase e _ => exact (e h).elim
    · have m := rawTwin p
      simp only [raw,depth] at bound
      cases hi : path 0 with
      | false =>
        obtain ⟨k,hk⟩ := ih (x := ap (act s false) x) (y := ap (act s false) y) (nextClosed hs false) ⟨actClosed hs false,hx⟩
          ⟨actClosed hs false,hy⟩ r₀ t₀ m.1 (fun i => path (i+1)) (by omega)
        refine ⟨k+1,?_⟩
        rw [List.ofFn_succ]
        simpa only [Fin.val_zero,hi,walk,Fin.val_succ] using hk
      | true =>
        obtain ⟨k,hk⟩ := ih (x := ap (act s true) x) (y := ap (act s true) y) (nextClosed hs true) ⟨actClosed hs true,hx⟩
          ⟨actClosed hs true,hy⟩ r₁ t₁ m.2 (fun i => path (i+1)) (by omega)
        refine ⟨k+1,?_⟩
        rw [List.ofFn_succ]
        simpa only [Fin.val_zero,hi,walk,Fin.val_succ] using hk

/-- Every equality of generated trees forces an equality of the carried
terms after a finite prefix on *each* infinite path. -/
theorem trace {s x y} (hs : Closed s) (hx : Closed x) (hy : Closed y)
    (e : H (tree s x) (tree s y)) (path : Nat → Bool) :
    ∃ k, H (walk s x (List.ofFn (fun i : Fin k => path i.val)))
           (walk s y (List.ofFn (fun i : Fin k => path i.val))) := by
  obtain ⟨a,_,r,t,p⟩ := e.join
  exact traceAux hs hx hy r t p path _ (Nat.lt_succ_self (depth a))

end Guard
end RangeH
