import RangeH.Data
import RangeH.Control

namespace RangeH

open Tm Guard

namespace Code

/- Diagonal enumeration of pairs of naturals. -/
def diag : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      match diag n with
      | (0, b) => (b + 1, 0)
      | (a + 1, b) => (a, b + 1)

theorem diag_sum : ∀ n, (diag n).1 + (diag n).2 ≤ n := by
  intro n
  induction n with
  | zero => simp [diag]
  | succ n ih =>
      cases h : diag n with
      | mk a b =>
          cases a with
          | zero => simpa [diag, h] using ih
          | succ a =>
              simp [diag, h] at ih ⊢
              omega

theorem diag_fst_lt {n a b : Nat} (h : diag n = (a + 1, b)) : a < n := by
  have hs := diag_sum n
  rw [h] at hs
  omega

theorem diag_snd_lt {n a b : Nat} (h : diag n = (a + 1, b)) : b < n := by
  have hs := diag_sum n
  rw [h] at hs
  omega

theorem diag_surj_sum : ∀ s b, b ≤ s → ∃ n, diag n = (s - b, b) := by
  intro s
  induction s with
  | zero =>
      intro b hb
      have : b = 0 := by omega
      subst b
      exact ⟨0, rfl⟩
  | succ s ih =>
      have inner : ∀ b, b ≤ s + 1 → ∃ n, diag n = (s + 1 - b, b) := by
        intro b
        induction b with
        | zero =>
            intro hb
            obtain ⟨n, hn⟩ := ih s (by omega)
            refine ⟨n + 1, ?_⟩
            have hn' : diag n = (0, s) := by simpa using hn
            simp [diag, hn']
        | succ b ihb =>
            intro hb
            obtain ⟨n, hn⟩ := ihb (by omega)
            refine ⟨n + 1, ?_⟩
            have e : s + 1 - b = (s + 1 - (b + 1)) + 1 := by omega
            simp [diag, hn, e]
      intro b hb
      exact inner b hb

theorem diag_surj (a b : Nat) : ∃ n, diag n = (a, b) := by
  obtain ⟨n, hn⟩ := diag_surj_sum (a + b) b (by omega)
  refine ⟨n, ?_⟩
  have e : a + b - b = a := by omega
  simpa [e] using hn

/- Raw terms in the diagonal order. -/
def enumerationTerm : Nat → Tm
  | 0 => v 0
  | n + 1 =>
      match _d : diag n with
      | (0, b) => v b
      | (1, b) => lam (enumerationTerm b)
      | (a + 2, b) => ap (enumerationTerm a) (enumerationTerm b)
  termination_by n => n
  decreasing_by
    all_goals
      have h := diag_sum n
      rw [_d] at h
      omega

theorem enumerationTerm_diag_zero {n b : Nat} (h : diag n = (0, b)) :
    enumerationTerm (n + 1) = v b := by
  rw [enumerationTerm, h]

theorem enumerationTerm_diag_one {n b : Nat} (h : diag n = (1, b)) :
    enumerationTerm (n + 1) = lam (enumerationTerm b) := by
  rw [enumerationTerm, h]

theorem enumerationTerm_diag_app {n a b : Nat} (h : diag n = (a + 2, b)) :
    enumerationTerm (n + 1) = ap (enumerationTerm a) (enumerationTerm b) := by
  rw [enumerationTerm, h]

theorem enumeration_surj : ∀ x : Tm, ∃ n, enumerationTerm n = x := by
  intro x
  induction x with
    | v i =>
        obtain ⟨n, hn⟩ := diag_surj 0 i
        refine ⟨n + 1, ?_⟩
        rw [enumerationTerm, hn]
    | lam b ih =>
        obtain ⟨m, hb⟩ := ih
        obtain ⟨n, hn⟩ := diag_surj 1 m
        refine ⟨n + 1, ?_⟩
        rw [enumerationTerm, hn]
        simp only
        rw [hb]
    | ap f a ihf iha =>
        obtain ⟨m, hf⟩ := ihf
        obtain ⟨k, ha⟩ := iha
        obtain ⟨n, hn⟩ := diag_surj (m + 2) k
        refine ⟨n + 1, ?_⟩
        rw [enumerationTerm, hn]
        simp only
        rw [hf, ha]

def enumeration : Listing where
  term := enumerationTerm
  covers := by
    intro x hx
    clear hx
    exact enumeration_surj x

def diagCode (n : Nat) : Tm := box (num (diag n).1) (num (diag n).2)

theorem diagCodeClosed (n : Nat) : Closed (diagCode n) :=
  by
    exact boxBdd (numClosed _) (numClosed _)

theorem diagProgram : C num diagCode := by
  apply C.recursive num diagCode id
  intro I x a r cr ca hr
  apply ca.byNat
  · intro J k hk
    refine (C.lit (diagCodeClosed 0)).post ?_
    intro j
    rw [hk j]
    exact Red.refl _
  · intro J k m eq hm
    simp only [eq]
    have rd : C (fun j => x (k j)) (fun j => diagCode (m j)) :=
      ((cr.change k).app hm).post (fun j => hr (k j) (m j) (by
        simp only [id]
        rw [eq]
        exact Nat.lt_succ_self _))
    have dfirst : C (fun j => x (k j))
        (fun j => num ((diag (m j)).1)) := by
      simpa [diagCode] using rd.fst
    have dsecond : C (fun j => x (k j))
        (fun j => num ((diag (m j)).2)) := by
      simpa [diagCode] using rd.snd
    apply dfirst.byNat
    · intro J₁ k₁ hz
      have d₂ := dsecond.change k₁
      have inc := d₂.succ
      have zero : C (fun j => x (k (k₁ j))) (fun _ => num 0) :=
        C.lit (numClosed 0)
      refine (inc.duo zero).post ?_
      intro j
      cases hdiag : diag (m (k₁ j)) with
      | mk c d =>
          cases c with
          | zero =>
              simp [diagCode, diag, hdiag]
              exact Red.refl _
          | succ c =>
              have bad := hz j
              rw [hdiag] at bad
              cases bad
    · intro J₁ k₁ m₁ eq₁ hm₁
      have d₂ := dsecond.change k₁
      have inc := d₂.succ
      refine (hm₁.duo inc).post ?_
      intro j
      cases hdiag : diag (m (k₁ j)) with
      | mk c d =>
          cases c with
          | zero =>
              have bad := eq₁ j
              rw [hdiag] at bad
              omega
          | succ c =>
              have efirst := eq₁ j
              rw [hdiag] at efirst
              have em : m₁ j = c := by omega
              simp [diagCode, diag, hdiag, em]
              exact Red.refl _

def enumCode (n : Nat) : Tm := tm (enumerationTerm n)

theorem enumCodeClosed (n : Nat) : Closed (enumCode n) :=
  tmClosed _

theorem enumProgram : C num (fun n => tm (enumeration.term n)) := by
  change C num enumCode
  apply C.recursive num enumCode id
  intro I x a r cr ca hr
  apply ca.byNat
  · intro J k hk
    refine (C.lit (enumCodeClosed 0)).post ?_
    intro j
    rw [hk j]
    exact Red.refl _
  · intro J k m eq hm
    simp only [eq]
    have rd : C (fun j => x (k j)) (fun j => diagCode (m j)) :=
      diagProgram.pull m hm
    have dfirst : C (fun j => x (k j))
        (fun j => num ((diag (m j)).1)) := by
      simpa [diagCode] using rd.fst
    have dsecond : C (fun j => x (k j))
        (fun j => num ((diag (m j)).2)) := by
      simpa [diagCode] using rd.snd
    have call : ∀ {L : Type} (q : L → J) (z : L → Nat),
        (∀ l, z l ≤ m (q l)) →
        C (fun l => x (k (q l))) (fun l => num (z l)) →
        C (fun l => x (k (q l))) (fun l => enumCode (z l)) := by
      intro L q z hz cz
      refine ((cr.change (fun l => k (q l))).app cz).post ?_
      intro l
      exact hr (k (q l)) (z l) (by
        rw [eq]
        exact Nat.lt_succ_of_le (hz l))
    apply dfirst.byNat
    · intro J₁ k₁ hz
      have second := dsecond.change k₁
      refine second.vr.post ?_
      intro j
      cases hdiag : diag (m (k₁ j)) with
      | mk c d =>
          cases c with
          | zero =>
              rw [enumCode, enumerationTerm, hdiag]
              simp
              exact Red.refl _
          | succ c =>
              have bad := hz j
              rw [hdiag] at bad
              cases bad
    · intro J₁ k₁ m₁ eq₁ hm₁
      apply hm₁.byNat
      · intro J₂ k₂ hz₂
        have second := dsecond.change (fun j => k₁ (k₂ j))
        have hle : ∀ j, (diag (m (k₁ (k₂ j)))).2 ≤ m (k₁ (k₂ j)) := by
          intro j
          cases hdiag : diag (m (k₁ (k₂ j))) with
          | mk c d =>
              have efirst := eq₁ (k₂ j)
              rw [hdiag] at efirst
              have ezero := hz₂ j
              have hsum := diag_sum (m (k₁ (k₂ j)))
              rw [hdiag] at hsum
              omega
        have enumB := call (q := fun j => k₁ (k₂ j))
          (z := fun j => (diag (m (k₁ (k₂ j)))).2) hle second
        refine enumB.abs.post ?_
        intro j
        cases hdiag : diag (m (k₁ (k₂ j))) with
        | mk c d =>
            have efirst := eq₁ (k₂ j)
            rw [hdiag] at efirst
            have ezero := hz₂ j
            simp at efirst
            have ec : c = 1 := by omega
            have hdiag' : diag (m (k₁ (k₂ j))) = (1, d) := by
              simpa [ec] using hdiag
            rw [enumCode, enumerationTerm_diag_one hdiag']
            exact Red.refl _
      · intro J₂ k₂ m₂ eq₂ hm₂
        have second := dsecond.change (fun j => k₁ (k₂ j))
        have hleft : ∀ j, m₂ j ≤ m (k₁ (k₂ j)) := by
          intro j
          cases hdiag : diag (m (k₁ (k₂ j))) with
          | mk c d =>
              have efirst := eq₁ (k₂ j)
              rw [hdiag] at efirst
              simp at efirst
              have esecond := eq₂ j
              have hsum := diag_sum (m (k₁ (k₂ j)))
              rw [hdiag] at hsum
              omega
        have hright : ∀ j, (diag (m (k₁ (k₂ j)))).2 ≤ m (k₁ (k₂ j)) := by
          intro j
          cases hdiag : diag (m (k₁ (k₂ j))) with
          | mk c d =>
              have hsum := diag_sum (m (k₁ (k₂ j)))
              rw [hdiag] at hsum
              omega
        have left := call (q := fun j => k₁ (k₂ j)) (z := m₂) hleft hm₂
        have right := call (q := fun j => k₁ (k₂ j))
          (z := fun j => (diag (m (k₁ (k₂ j)))).2) hright second
        refine (left.node right).post ?_
        intro j
        cases hdiag : diag (m (k₁ (k₂ j))) with
        | mk c d =>
            have efirst := eq₁ (k₂ j)
            rw [hdiag] at efirst
            simp at efirst
            have esecond := eq₂ j
            have ec : c = m₂ j + 2 := by omega
            have hdiag' : diag (m (k₁ (k₂ j))) = (m₂ j + 2, d) := by
              simpa [ec] using hdiag
            rw [enumCode, enumerationTerm_diag_app hdiag']
            exact Red.refl _

end Code

end RangeH
