import extension.Preorders

/- Every finite failure of meets contains the five-point pattern.
   A cover by five representatives, up to mutual comparison, makes
   this pattern exact after identifying the ties. -/
namespace RangeH.Marks
open Tm Frontier Spaced

variable {f : Tm} {n : Nat}

variable {a b c d : Tm}

def Mutual (a b : Tm) := Below a b ∧ Below b a

theorem Mutual.congr (h : Mutual a b) (k : Mutual c d) : Below a c ↔ Below b d :=
  ⟨fun p => h.2.trans (p.trans k.1),fun p => h.1.trans (p.trans k.2)⟩

private theorem ofH (h : H a b) : Mutual a b := ⟨.eq h,.eq h.symm⟩

/-- Choose a maximal lower bound among the seed z and the list entries. -/
private theorem maximal {α : Type} (v : α → Tm) (low : α → Prop)
    {z : α} (hz : low z) (l : List α) :
    ∃ a, low a ∧ ∀ b, b ∈ l → low b → Below (v a) (v b) → Below (v b) (v a) := by
  induction l with
  | nil => exact ⟨z,hz,by simp⟩
  | cons b l ih =>
    obtain ⟨a,p,h⟩ := ih
    by_cases k : low b ∧ Below (v a) (v b)
    · refine ⟨b,k.1,fun c hc u e => ?_⟩
      rcases List.mem_cons.mp hc with rfl|d
      · exact .refl _
      exact (h c d u (k.2.trans e)).trans k.2
    refine ⟨a,p,fun c hc u e => ?_⟩
    rcases List.mem_cons.mp hc with rfl|d
    · exact (k ⟨u,e⟩).elim
    exact h c d u e

private def HasIndexMeets (v : Fin n → Tm) :=
  ∀ i j, ∃ k, ∀ q, Below (v q) (v k) ↔ Below (v q) (v i) ∧ Below (v q) (v j)

/-- Failure gives two incomparable common lower bounds. Taking
    one of them maximal makes an interpolant impossible. -/
private theorem missing {v : Fin n → Tm} (z : Fin n) (least : ∀ i, Below (v z) (v i))
    (bad : ¬ HasIndexMeets v) :
    ∃ a b i j, (Below (v a) (v i) ∧ Below (v a) (v j)) ∧
      (Below (v b) (v i) ∧ Below (v b) (v j)) ∧
      ¬ ∃ k, Below (v a) (v k) ∧ Below (v b) (v k) ∧
        Below (v k) (v i) ∧ Below (v k) (v j) := by
  obtain ⟨i,h⟩ := Classical.not_forall.mp bad
  obtain ⟨j,m⟩ := Classical.not_forall.mp h
  let low (q : Fin n) := Below (v q) (v i) ∧ Below (v q) (v j)
  obtain ⟨a,ha,top⟩ := maximal v low (z := z) ⟨least i,least j⟩ (List.ofFn id)
  have other : ∃ b, low b ∧ ¬ Below (v b) (v a) := by
    apply Classical.byContradiction
    intro no
    apply m
    refine ⟨a,fun q => ⟨fun p => ⟨p.trans ha.1,p.trans ha.2⟩,fun p => ?_⟩⟩
    exact Classical.byContradiction fun e => no ⟨q,p,e⟩
  obtain ⟨b,hb,ne⟩ := other
  refine ⟨a,b,i,j,ha,hb,?_⟩
  rintro ⟨q,u,w,t⟩
  exact ne (w.trans (top q (by simp) t u))

/-- The order on the five selected indices is forced, even when
    other indices can be mutually comparable. -/
private theorem pattern {v : Fin n → Tm} (z : Fin n) (least : ∀ i, Below (v z) (v i))
    (bad : ¬ HasIndexMeets v) :
    ∃ p : Fin 5 → Fin n, ∀ u t, Below (v (p u)) (v (p t)) ↔ forkLe u t := by
  obtain ⟨a,b,i,j,⟨ai,aj⟩,⟨bi,bj⟩,h⟩ := missing z least bad
  have ab : ¬ Below (v a) (v b) := fun e => h ⟨b,e,.refl _,bi,bj⟩
  have ba : ¬ Below (v b) (v a) := fun e => h ⟨a,.refl _,e,ai,aj⟩
  have ij : ¬ Below (v i) (v j) := fun e => h ⟨i,ai,bi,.refl _,e⟩
  have ji : ¬ Below (v j) (v i) := fun e => h ⟨j,aj,bj,e,.refl _⟩
  have az : ¬ Below (v a) (v z) := fun e => ab (e.trans (least _))
  have bz : ¬ Below (v b) (v z) := fun e => ba (e.trans (least _))
  have iz : ¬ Below (v i) (v z) := fun e => ij (e.trans (least _))
  have jz : ¬ Below (v j) (v z) := fun e => ji (e.trans (least _))
  have ia : ¬ Below (v i) (v a) := fun e => ij (e.trans aj)
  have ib : ¬ Below (v i) (v b) := fun e => ij (e.trans bj)
  have ja : ¬ Below (v j) (v a) := fun e => ji (e.trans ai)
  have jb : ¬ Below (v j) (v b) := fun e => ji (e.trans bi)
  let p (u : Fin 5) := match u.val with
    | 0 => z
    | 1 => a
    | 2 => b
    | 3 => i
    | _ => j
  have cases5 (u : Fin 5) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  refine ⟨p,fun u t => ?_⟩
  rcases cases5 u with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 t with rfl|rfl|rfl|rfl|rfl <;>
    (first | exact iff_of_true (by first | exact least _ | exact Below.refl _ | assumption) (by unfold forkLe; decide)
           | exact iff_of_false (by assumption) (by unfold forkLe; decide))

private theorem ontoFive {p : Fin 5 → Fin 5} (inj : Function.Injective p) :
    Function.Surjective p := by
  let all : List (Fin 5) := [0,1,2,3,4]
  have nd : all.Nodup := by decide
  have pair : (all.map p).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun h e => h (inj e)))
  intro x
  apply Classical.byContradiction
  intro no
  have out : x ∉ all.map p := by
    intro h
    obtain ⟨u,_,e⟩ := List.mem_map.mp h
    exact no ⟨u,e⟩
  have nd' := List.nodup_cons.mpr ⟨out,pair⟩
  have k := nd'.length_le_of_subset (l₂ := List.ofFn (id : Fin 5 → Fin 5)) (by
    intro a _; exact List.mem_ofFn.mpr ⟨a,rfl⟩)
  simp [all] at k

/-- Any finite cover up to mutual comparison must contain the
    five-point order when the image lacks a meet. -/
theorem containsFive {v : Fin n → Tm}
    (hit : ∀ i, ∃ x, Closed x ∧ H (ap f x) (v i))
    (cover : ∀ x, Closed x → ∃ i, Mutual (ap f x) (v i))
    (bad : ¬ HasMeets f) :
    ∃ p : Fin 5 → Fin n, Function.Injective p ∧
      ∀ u t, Below (v (p u)) (v (p t)) ↔ forkLe u t := by
  obtain ⟨z,hz⟩ := cover bot co
  have least (q) : Below (v z) (v q) := by
    obtain ⟨u,cu,hu⟩ := hit q
    exact (hz.congr (ofH hu)).mp ((leastOutput f).2 u cu)
  have m : ¬ HasIndexMeets v := by
    intro law
    apply bad
    intro x y cx cy
    obtain ⟨i,hi⟩ := cover x cx
    obtain ⟨j,hj⟩ := cover y cy
    obtain ⟨k,hk⟩ := law i j
    obtain ⟨w,cw,hw⟩ := hit k
    refine ⟨w,cw,fun t ct => ?_⟩
    obtain ⟨q,hq⟩ := cover t ct
    rw [hq.congr (ofH hw),hq.congr hi,hq.congr hj]
    exact hk q
  obtain ⟨p,cmp⟩ := pattern z least m
  refine ⟨p,?_,cmp⟩
  intro i j e
  apply (diagram 5 (by decide)).anti
  · exact (cmp i j).mp (by rw [e]; exact .refl _)
  · exact (cmp j i).mp (by rw [e]; exact .refl _)

/-- With only five representatives in a cover up to mutual
    comparison, missing a meet determines the relation on all five. -/
theorem fiveCover {v : Fin 5 → Tm}
    (hit : ∀ i, ∃ x, Closed x ∧ H (ap f x) (v i))
    (cover : ∀ x, Closed x → ∃ i, Mutual (ap f x) (v i))
    (bad : ¬ HasMeets f) :
    ∃ p : Fin 5 → Fin 5, Function.Surjective p ∧
      ∀ u t, Below (v (p u)) (v (p t)) ↔ forkLe u t := by
  obtain ⟨p,inj,order⟩ := containsFive hit cover bad
  exact ⟨p,ontoFive inj,order⟩

/-- At the five-value minimum the diagram is unique up to isomorphism
    on the actual H-classes. -/
theorem fiveShape (r : ExactRange f 5) (bad : ¬ HasMeets f) :
    ∃ w, Presents (diagram 5 (by decide)) f w := by
  obtain ⟨cf,v,hit,_,cover⟩ := r
  obtain ⟨p,onto,order⟩ := fiveCover hit (fun x cx => by
    obtain ⟨i,h⟩ := cover x cx
    exact ⟨i,ofH h⟩) bad
  obtain ⟨t,ct⟩ := Classical.skolem.mp hit
  let w (i) := ap f (t (p i))
  refine ⟨w,cf,fun i => ⟨cf,(ct _).1⟩,?_,fun i => ⟨_,(ct _).1,.refl _⟩,?_⟩
  · intro x cx
    obtain ⟨i,h⟩ := cover x cx
    obtain ⟨u,rfl⟩ := onto i
    exact ⟨u,h.trans (ct _).2.symm⟩
  · exact fun i j => (Below.congr (ct _).2 (ct _).2).trans (order i j)

theorem fiveAntisymmetric (r : ExactRange f 5) (bad : ¬ HasMeets f) :
    AntisymmetricImage f := by
  obtain ⟨_,p⟩ := fiveShape r bad
  exact p.antisymmetric

/-- The first index is an extra copy of k. The other five enumerate
    the diagram in its original order. -/
def collapse (k : Fin 5) : Fin 6 → Fin 5 := Fin.cases k id

private theorem tiedIndices {v : Fin 6 → Tm}
    (cover : ∀ x, Closed x → ∃ i, H (ap f x) (v i))
    (fail : ¬ AntisymmetricImage f) :
    ∃ i j, i ≠ j ∧ Mutual (v i) (v j) := by
  apply Classical.byContradiction
  intro no
  apply fail
  intro x y cx cy l k
  obtain ⟨i,hi⟩ := cover x cx
  obtain ⟨j,hj⟩ := cover y cy
  by_cases e : i = j
  · subst j; exact hi.trans hj.symm
  exact (no ⟨i,j,e,(Below.congr hi hj).mp l,(Below.congr hj hi).mp k⟩).elim

private theorem skipIndex (i : Fin 6) :
    ∃ skip : Fin 5 → Fin 6, (∀ a, skip a ≠ i) ∧ ∀ q, q ≠ i → ∃ a, skip a = q := by
  let skip (a : Fin 5) : Fin 6 := ⟨if a.val < i.val then a.val else a.val+1,by split <;> omega⟩
  refine ⟨skip,?_,?_⟩
  · intro a; simp only [skip,ne_eq,Fin.ext_iff]; split <;> omega
  intro q d
  by_cases p : q.val < i.val
  · exact ⟨⟨q.val,by omega⟩,by simp [skip,p]⟩
  refine ⟨⟨q.val - 1,by omega⟩,Fin.ext ?_⟩
  simp only [skip]
  split <;> omega

/-- If a six-value range fails both laws, then its actual order is
    the five-point diagram with exactly one point doubled. No
    assumption is made about which point is doubled. -/
theorem sixShape (r : ExactRange f 6) (bad : ¬ HasMeets f) (fail : ¬ AntisymmetricImage f) :
    ∃ (k : Fin 5) (w : Fin 6 → Tm), (∀ a, Closed (w a)) ∧
      (∀ x, Closed x → ∃ a, H (ap f x) (w a)) ∧
      (∀ a, ∃ x, Closed x ∧ H (ap f x) (w a)) ∧
      (∀ a b, H (w a) (w b) ↔ a = b) ∧
      (∀ a b, Below (w a) (w b) ↔ forkLe (collapse k a) (collapse k b)) := by
  obtain ⟨cf,v,hit,sep,cover⟩ := r
  obtain ⟨i,j,d,tie⟩ := tiedIndices cover fail
  obtain ⟨skip,out,keep⟩ := skipIndex i
  obtain ⟨s,js⟩ := keep j (Ne.symm d)
  have small (x) (cx : Closed x) : ∃ a, Mutual (ap f x) (v (skip a)) := by
    obtain ⟨q,h⟩ := cover x cx
    by_cases e : q = i
    · subst q
      refine ⟨s,?_⟩
      rw [js]
      exact ⟨.trans (.eq h) tie.1,.trans tie.2 (.eq h.symm)⟩
    obtain ⟨a,rfl⟩ := keep q e
    exact ⟨a,ofH h⟩
  obtain ⟨p,onto,ord⟩ := fiveCover (v := fun a => v (skip a)) (fun _ => hit _) small bad
  obtain ⟨k,rfl⟩ := onto s
  let idx : Fin 6 → Fin 6 := Fin.cases i (fun a => skip (p a))
  have inject : Function.Injective idx := by
    intro a b h
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact (out _ h.symm).elim
    · exact (out _ h).elim
    · rename_i a b
      apply congrArg Fin.succ
      apply (diagram 5 (by decide)).anti
      · apply (ord a b).mp; rw [show skip (p a) = skip (p b) from h]; exact .refl _
      · apply (ord b a).mp; rw [show skip (p a) = skip (p b) from h]; exact .refl _
  have equiv (a) : Mutual (v (idx a)) (v (skip (p (collapse k a)))) := by
    cases a using Fin.cases with
    | zero =>
      change Mutual (v i) (v (skip (p k)))
      rw [js]; exact tie
    | succ a => exact ofH (.refl _)
  obtain ⟨t,ct⟩ := Classical.skolem.mp hit
  let w (a) := ap f (t (idx a))
  have hw (a) : H (w a) (v (idx a)) := (ct _).2
  refine ⟨k,w,fun a => ⟨cf,(ct _).1⟩,?_,fun a => ⟨_,(ct _).1,.refl _⟩,?_,?_⟩
  · intro x cx
    obtain ⟨q,h⟩ := cover x cx
    by_cases e : q = i
    · subst q; exact ⟨0,h.trans (hw 0).symm⟩
    obtain ⟨s,rfl⟩ := keep q e
    obtain ⟨a,rfl⟩ := onto s
    exact ⟨a.succ,h.trans (hw a.succ).symm⟩
  · intro a b
    refine ⟨fun h => inject ?_,by rintro rfl; exact .refl _⟩
    exact Classical.byContradiction fun ne => sep _ _ ne ((hw a).symm.trans (h.trans (hw b)))
  · intro a b
    exact (Below.congr (hw a) (hw b)).trans (((equiv a).congr (equiv b)).trans (ord _ _))

end RangeH.Marks
