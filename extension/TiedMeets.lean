import extension.MeetShape

/- Restrict the antisymmetry question to ranges missing a meet.
   Five forces antisymmetry. At each size from six on, this restriction
   is equivalent to the full question. -/
namespace RangeH.Marks
open Tm Frontier Spaced

/-- Doubling a specified nonleast point is possible precisely when
    global antisymmetry fails. This includes either middle point. -/
theorem doubledNonleast (k : Fin 5) (hk : k ≠ 0) :
    Occurs (fun a b => forkLe (collapse k a) (collapse k b)) ↔ ¬ AntisymmetricH := by
  let t := diagram 5 (by decide)
  rw [uniqueLeastSpectrum (r := fun a b => forkLe (collapse k a) (collapse k b))
    (List.ofFn id) (fun a => List.mem_ofFn.mpr ⟨a,rfl⟩) (fun _ => t.refl _)
    (fun l r => t.trans l r) (Fin.succ (0 : Fin 5)) (fun _ => t.least _) (by
      intro i h
      have eq : collapse k i = 0 := t.anti h (t.least _)
      cases i using Fin.cases with
      | zero => exact (hk eq).elim
      | succ i => exact congrArg Fin.succ (show i = 0 from eq))]
  refine ⟨fun h p => ?_,fun h p => (h p).elim⟩
  have eq := h p 0 k.succ (t.refl k) (t.refl k)
  exact k.succ_ne_zero eq.symm

/-- Duplicate the point 4 in the five-point diagram. Its copies
    cannot interpolate between the two middle and the two upper points. -/
private def code {n} (i : Fin n) : Fin 5 := ⟨min i.val 4,by omega⟩

private def repeated {n} (i j : Fin n) := forkLe (code i) (code j)

private theorem repeatedOccurs (n : Nat) (hn : 6 ≤ n) (bad : ¬ AntisymmetricH) :
    Occurs (@repeated n) := by
  apply (uniqueLeastSpectrum (List.ofFn id) (fun _ => by simp) _ _ ⟨0,by omega⟩ _ _).mpr
  · intro h; exact (bad h).elim
  · intro i; exact (diagram 5 (by decide)).refl _
  · intro i j k; exact (diagram 5 (by decide)).trans
  · intro i; exact .inl rfl
  · intro i; simp only [repeated,code,forkLe,Fin.ext_iff]; omega

theorem tiedMeetExamples (n : Nat) (hn : 6 ≤ n) (bad : ¬ AntisymmetricH) :
    ∃ f, ExactRange f n ∧ ¬ HasMeets f ∧ ¬ AntisymmetricImage f := by
  obtain ⟨g,cg,w,_,cover,hit,sep,ord⟩ := repeatedOccurs n hn bad
  have cmp {x y i j} (u : H (ap g x) (w i)) (t : H (ap g y) (w j)) :
      Below (ap g x) (ap g y) ↔ repeated i j :=
    (Below.congr u t).trans (ord i j)
  obtain ⟨a,ca,ha⟩ := hit ⟨1,by omega⟩
  obtain ⟨b,cb,hb⟩ := hit ⟨2,by omega⟩
  obtain ⟨c,cc,hc⟩ := hit ⟨3,by omega⟩
  obtain ⟨d,cd,hd⟩ := hit ⟨4,by omega⟩
  obtain ⟨e,ce,he⟩ := hit ⟨5,by omega⟩
  refine ⟨g,⟨cg,w,hit,fun i j ne h => ne ((sep i j).mp h),cover⟩,?_,?_⟩
  · intro law
    obtain ⟨m,cm,k⟩ := law c d cc cd
    obtain ⟨i,hi⟩ := cover m cm
    have lo := (k m cm).mp (.refl _)
    have ic := (cmp hi hc).mp lo.1
    have id := (cmp hi hd).mp lo.2
    obtain ⟨ac,ad,bc,bd,gap⟩ := diagramGap 5 (by decide)
    have ai := (cmp ha hi).mp ((k a ca).mpr ⟨(cmp ha hc).mpr ac,(cmp ha hd).mpr ad⟩)
    have bi := (cmp hb hi).mp ((k b cb).mpr ⟨(cmp hb hc).mpr bc,(cmp hb hd).mpr bd⟩)
    exact gap ⟨code i,ai,bi,ic,id⟩
  · intro h
    have same := (diagram 5 (by decide)).refl 4
    have de := h d e cd ce ((cmp hd he).mpr same) ((cmp he hd).mpr same)
    have eq := (sep _ _).mp (hd.symm.trans (de.trans he))
    simp at eq

/-- Exact conditional spectrum for simultaneous failure of binary
    meets and antisymmetry on the very same range. -/
theorem tiedMeetSpectrum (n : Nat) :
    (∃ f, ExactRange f n ∧ ¬ HasMeets f ∧ ¬ AntisymmetricImage f) ↔
      6 ≤ n ∧ ¬ AntisymmetricH := by
  constructor
  · rintro ⟨g,r,missing,tied⟩
    refine ⟨?_,fun h => tied ((finiteCriterion.mp h) g n r)⟩
    have := meetSizeBound r missing
    by_cases e : n = 5
    · subst n; exact (tied (fiveAntisymmetric r missing)).elim
    omega
  · rintro ⟨h,k⟩; exact tiedMeetExamples n h k

end RangeH.Marks
