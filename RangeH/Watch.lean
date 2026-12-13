import RangeH.Runtime
import RangeH.Control

namespace RangeH.Code
open Tm Guard

def ls : List Tm → Tm
  | [] => box (pick false) ident
  | t::ts => box (pick true) (box (tm t) (ls ts))

def alarm : List Tm → Bool
  | [] => false
  | t::ts => headB t || alarm ts

theorem quiet {ts} : alarm ts = false ↔ ∀ t, t ∈ ts → ¬ Hnf t := by
  induction ts with
  | nil => simp [alarm]
  | cons t ts ih =>
    have k : headB t = false ↔ ¬ Hnf t := by rw [← headB_spec]; simp
    simp only [alarm, Bool.or_eq_false_iff, k, ih,List.mem_cons]
    constructor
    · rintro ⟨h,g⟩ a (rfl|m)
      · exact h
      · exact g a m
    · intro h
      exact ⟨h t (.inl rfl),fun a m => h a (.inr m)⟩

theorem lsClosed (ts) : Closed (ls ts) := by
  induction ts with
  | nil => exact boxBdd (pickClosed false) ci
  | cons t ts ih => exact boxBdd (pickClosed true) (boxBdd (tmClosed t) ih)

theorem C.cons {I : Type} {u t : I → Tm} {s : I → List Tm}
    (a : C u (fun i => tm (t i))) (b : C u (fun i => ls (s i))) :
    C u (fun i => ls (t i :: s i)) := (C.lit (pickClosed true)).duo (a.duo b)

def watching (ts) := box (pick (alarm ts)) (ls (ts.map pass))

theorem watchProg : C ls watching := by
  apply C.recursive _ _ List.length
  intro I u a r cr ca ih
  have tag : C u (fun i => pick (!(a i).isEmpty)) := by
    refine (ca.app (C.lit (pickClosed false))).post ?_
    intro i; cases a i <;> exact projL _ _
  apply tag.split
  · intro J k e
    have z (j) : a (k j) = [] := by
      have h := e j
      cases q : a (k j) with
      | nil => rfl
      | cons => rw [q] at h; cases h
    simp only [z]
    exact C.lit (boxBdd (pickClosed false) (lsClosed []))
  · intro J k e
    have decomp (j) : ∃ p : Tm × List Tm, a (k j) = p.1 :: p.2 := by
      have h := e j
      cases q : a (k j) with
      | nil => rw [q] at h; cases h
      | cons t ts => exact ⟨(t,ts),rfl⟩
    let t := fun j => (Classical.choose (decomp j)).1
    let ts := fun j => (Classical.choose (decomp j)).2
    have eq (j) : a (k j) = t j :: ts j := Classical.choose_spec (decomp j)
    have raw : C (fun j => u (k j)) (fun j => box (tm (t j)) (ls (ts j))) := by
      refine ((ca.change k).app (C.lit (pickClosed true))).post ?_
      intro j; rw [eq]; exact projR _ _
    have q : C (fun j => u (k j)) (fun j => box (pick (alarm (ts j))) (ls ((ts j).map pass))) :=
      ((cr.change k).app raw.snd).post (fun j => ih (k j) (ts j) (by rw [eq]; simp))
    have g := headProg.pull t raw.fst
    have h : C (fun j => u (k j)) (fun j => pick (headB (t j) || alarm (ts j))) := by
      refine ((g.app q.fst).app (C.lit (pickClosed true))).post ?_
      intro j; cases headB (t j) with
      | false => exact chooseL _ _
      | true => exact chooseR _ _
    simp only [eq,watching,alarm,List.map_cons]
    exact h.duo ((passProg.pull t raw.fst).cons q.snd)

def config (c : Config) := box (num c.index) (box (tm c.tape) (ls c.watch))

theorem configClosed (c) : Closed (config c) :=
  boxBdd (numClosed _) (boxBdd (tmClosed _) (lsClosed _))

variable {e : Listing}

theorem indexProg : C config (fun c => num c.index) :=
  (C.arg (fun c : Config => box (num c.index) (box (tm c.tape) (ls c.watch)))).fst
theorem tapeProg : C config (fun c => tm c.tape) :=
  (C.arg (fun c : Config => box (num c.index) (box (tm c.tape) (ls c.watch)))).snd.fst
theorem listProg : C config (fun c => ls c.watch) :=
  (C.arg (fun c : Config => box (num c.index) (box (tm c.tape) (ls c.watch)))).snd.snd

theorem alertProg : C config (fun c => pick (alarm c.watch)) :=
  C.fst (g := fun c : Config => ls (c.watch.map pass)) (watchProg.pull Config.watch listProg)

theorem tickProg : C config (fun c => ls (c.watch.map pass)) :=
  C.snd (f := fun c : Config => pick (alarm c.watch)) (watchProg.pull Config.watch listProg)

theorem challengeProg (h : C num (fun n => tm (e.term n))) :
    C config (fun c => tm (c.challenge e)) :=
  tapeProg.abs.node (h.pull Config.index indexProg)

theorem leftProg (h : C num (fun n => tm (e.term n))) :
    C config (fun c => config (c.left e)) :=
  indexProg.succ.duo ((tapeProg.node (C.lit (tmClosed ident))).duo
    ((challengeProg h).cons tickProg))

theorem rightProg : C (fun v : Config × Nat => box (config v.1) (num v.2))
    (fun v => config (v.1.right v.2)) := by
  have a := C.arg (fun v : Config × Nat => box (config v.1) (num v.2))
  let fst := fun v : Config × Nat => v.1
  have n := indexProg.pull fst a.fst
  have b := tapeProg.pull fst a.fst
  have t := tickProg.pull fst a.fst
  have h := blockCode.pull (fun v : Config × Nat => (v.2,v.1.tape)) (a.snd.duo b)
  exact n.succ.duo (h.duo t)

end RangeH.Code
