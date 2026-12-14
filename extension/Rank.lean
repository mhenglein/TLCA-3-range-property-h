import extension.HeadClocks

/- Ranks of head steps, after X. Peng, Double Fixed Points and Uniform
   Universal Generators, §3 (Hexagon 2612.01327v1). Two coordinates
   permit opposite comparisons. One coordinate suffices if both sides
   start at zero and we allow bounded drift. -/
namespace RangeH.Marks.Clock

structure Rank where
  l : Nat
  r : Nat

def zero : Rank := ⟨0,0⟩
def join (p q : Rank) : Rank := ⟨max p.l q.l, max p.r q.r⟩
def height (p : Rank) := p.l + p.r

/-- The two static choices remain available. The automatic choice
    uses the second coordinate precisely when it is already positive. -/
abbrev Mode := Option Bool

def tick (c : Mode) (p : Rank) : Rank :=
  if c.getD (decide (p.r = 0)) then ⟨p.l+1,p.r⟩ else ⟨p.l,p.r+1⟩

theorem tickHigh (c p) : height (tick c p) = height p + 1 := by
  unfold tick
  split <;> simp [height] <;> omega

theorem joinAssoc (a b c) : join (join a b) c = join a (join b c) := by
  simp [join,Nat.max_assoc]
theorem joinComm (a b) : join a b = join b a := by simp [join,Nat.max_comm]
@[simp] theorem joinZero (a) : join zero a = a := by cases a; simp [zero,join]

inductive L where
  | v (p : Rank) (i : Nat)
  | ap (p : Rank) (f a : L)
  | lam (p : Rank) (c : Mode) (b : L)

open L

def L.raw : L → Tm
  | v _ i => .v i
  | ap _ f a => .ap f.raw a.raw
  | lam _ _ b => .lam b.raw

def mark : Tm → L
  | .v i => v zero i
  | .ap f a => ap zero (mark f) (mark a)
  | .lam b => lam zero true (mark b)

@[simp] theorem rawMark (t : Tm) : (mark t).raw = t := by
  induction t <;> simp_all [mark,L.raw]

def root : L → Rank
  | v p _ | ap p _ _ | lam p _ _ => p

def rise (p : Rank) : L → L
  | v q i => v (join p q) i
  | ap q f a => ap (join p q) f a
  | lam q c b => lam (join p q) c b

@[simp] theorem rawRise (p t) : (rise p t).raw = t.raw := by cases t <;> rfl
@[simp] theorem riseZero (t) : rise zero t = t := by cases t <;> simp [rise]
theorem riseRise (p q t) : rise p (rise q t) = rise (join p q) t := by
  cases t <;> simp [rise,joinAssoc]

abbrev MapL := Nat → L
abbrev fresh : MapL := v zero

def liftL (r : Nat → Nat) : L → L
  | v p i => v p (r i)
  | ap p f a => ap p (liftL r f) (liftL r a)
  | lam p c b => lam p c (liftL (inc r) b)

def consL (a : L) (s : MapL) : MapL
  | 0 => a
  | i+1 => s i

def shiftL (s : MapL) : MapL := consL (fresh 0) (fun i => liftL Nat.succ (s i))

def fill (s : MapL) : L → L
  | v p i => rise p (s i)
  | ap p f a => ap p (fill s f) (fill s a)
  | lam p c b => lam p c (fill (shiftL s) b)

def plug (b x : L) := fill (consL x fresh) b

def fire (p r : Rank) (c : Mode) (b x : L) :=
  rise (join p (tick c r)) (plug b (rise (tick c r) x))

theorem liftRise (s p t) : liftL s (rise p t) = rise p (liftL s t) := by cases t <;> rfl

theorem fillRise (s p t) : fill s (rise p t) = rise p (fill s t) := by
  cases t with
  | v => exact (riseRise _ _ _).symm
  | ap | lam => rfl

@[simp] theorem rawLift (s t) : (liftL s t).raw = ren s t.raw := by
  induction t generalizing s <;> simp_all [liftL,L.raw,ren]

theorem rawFill (s t) : (fill s t).raw = sub (fun i => (s i).raw) t.raw := by
  induction t generalizing s with
  | v => simp [fill,sub,L.raw]
  | ap _ _ _ a b => simp [fill,sub,L.raw,a,b]
  | lam _ _ _ ih =>
    have e : (fun i => (shiftL s i).raw) = up (fun i => (s i).raw) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact rawLift _ _
    simp only [fill,sub,L.raw,ih,e]

@[simp] theorem rawFire (p r c b x) : (fire p r c b x).raw = inst b.raw x.raw := by
  rw [fire,rawRise,plug,rawFill,inst]
  congr 1
  funext i
  cases i with
  | zero => exact rawRise _ _
  | succ => rfl

@[simp] theorem liftId (t) : liftL id t = t := by
  have h : inc id = id := funext fun i => by cases i <;> rfl
  induction t <;> simp_all [liftL]

@[simp] theorem fillId (t) : fill fresh t = t := by
  have h : shiftL fresh = fresh := funext fun i => by cases i <;> rfl
  induction t with
  | v p i => change v (join p zero) i = v p i; rw [joinComm,joinZero]
  | ap _ _ _ ih ik => simp [fill,ih,ik]
  | lam _ _ _ ih => simp [fill,h,ih]

theorem liftLift (t r s) :
    liftL r (liftL s t) = liftL (fun i => r (s i)) t := by
  induction t generalizing r s with
  | v => rfl
  | ap _ _ _ a b => simp only [liftL,a,b]
  | lam _ _ _ a =>
    have h : (fun i => inc r (inc s i)) = inc (fun i => r (s i)) :=
      funext fun i => by cases i <;> rfl
    simp only [liftL,a,h]

theorem fillLift (t s r) :
    fill s (liftL r t) = fill (fun i => s (r i)) t := by
  induction t generalizing s r with
  | v => rfl
  | ap _ _ _ a b => simp only [liftL,fill,a,b]
  | lam _ _ _ a =>
    have h : (fun i => shiftL s (inc r i)) = shiftL (fun i => s (r i)) :=
      funext fun i => by cases i <;> rfl
    simp only [liftL,fill,a,h]

theorem liftFill (t r s) :
    liftL r (fill s t) = fill (fun i => liftL r (s i)) t := by
  induction t generalizing r s with
  | v => exact liftRise _ _ _
  | ap _ _ _ a b => simp only [liftL,fill,a,b]
  | lam _ _ _ a =>
    have h : (fun i => liftL (inc r) (shiftL s i)) = shiftL (fun i => liftL r (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change liftL (inc r) (liftL Nat.succ (s i)) = liftL Nat.succ (liftL r (s i))
        rw [liftLift,liftLift]; rfl
    simp only [liftL,fill,a,h]

theorem fillFill (t s r) :
    fill s (fill r t) = fill (fun i => fill s (r i)) t := by
  induction t generalizing s r with
  | v => exact fillRise _ _ _
  | ap _ _ _ a b => simp only [fill,a,b]
  | lam _ _ _ a =>
    have h : (fun i => fill (shiftL s) (shiftL r i)) = shiftL (fun i => fill s (r i)) := by
      funext i
      cases i with
      | zero => exact riseZero _
      | succ i =>
        change fill (shiftL s) (liftL Nat.succ (r i)) = liftL Nat.succ (fill s (r i))
        rw [fillLift,liftFill]; rfl
    simp only [fill,a,h]

theorem fillPlug (s b x) : fill s (plug b x) = plug (fill (shiftL s) b) (fill s x) := by
  rw [plug,plug,fillFill,fillFill]
  congr 1
  funext i
  cases i with
  | zero => exact (riseZero _).symm
  | succ i =>
    change rise zero (s i) = fill _ (liftL Nat.succ (s i))
    rw [riseZero,fillLift]
    exact (fillId _).symm

theorem liftFire (s p r c b x) :
    liftL s (fire p r c b x) = fire p r c (liftL (inc s) b) (liftL s x) := by
  simp only [fire,liftRise,plug,liftFill,fillLift]
  congr 2
  funext i
  cases i with
  | zero => exact liftRise _ _ _
  | succ => rfl

theorem fillFire (s p r c b x) :
    fill s (fire p r c b x) = fire p r c (fill (shiftL s) b) (fill s x) := by
  simp only [fire,fillRise,fillPlug]

end RangeH.Marks.Clock
