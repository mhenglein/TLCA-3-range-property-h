import extension.SentArgument

/- A delayed return may skip events on the other arm. The arm
   carrying the returned argument still has full coverage. -/
namespace RangeH.Marks.Clock
open L Frontier

variable {n m d i j : Nat} {x y z a b t u v : L} {rs : List Rank} {p r : Rank}

theorem Pop.raised (h : Pop x r y) (q : Rank) : Pop (rise q x) r (rise q y) := by
  induction h with
  | beta p r c b a =>
    change Pop (ap (join q p) _ _) _ _
    rw [fire,riseRise,← joinAssoc]
    exact .beta ..
  | more p _ _ i => exact .more p i

namespace Events

theorem Segment.raised (e : Segment x y) (p) : Segment (rise p x) (rise p y) := by
  induction e with
  | nil => exact .nil _
  | step j _ i => exact .step (j.raised p) i

def Routes (n : Nat) (x y a b : L) :=
  (Route n x a ∧ Flow n y b) ∨ (Flow n x a ∧ Route n y b)

theorem routes (p : Flow n x a) (q : Flow n y b) : Routes n x y a b :=
  .inl ⟨simple p,q⟩

theorem Routes.red (h : Routes n x y a b) : Red x.raw a.raw ∧ Red y.raw b.raw := by
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨p.red,q.raw⟩
  exact ⟨p.raw,q.red⟩

def Lands (n : Nat) (x a : L) := ∃ t r, Segment a t ∧ Flow n (rise r x) t

theorem Lands.live (h : Lands n x a) : Sol x.raw ↔ Sol a.raw := by
  obtain ⟨_,_,e,w⟩ := h
  have p := w.raw
  rw [rawRise] at p
  exact ⟨fun s => (s.fwd p).back e.red,fun s => (s.fwd e.red).back p⟩

def Delayed (n : Nat) (x a : L) :=
  ∀ ⦃p f z⦄, x = ap p f z → ∃ q g u, a = ap q g u ∧ Lands n z u

theorem delayed (r : Run x rs) (u : i ≤ rs.length) (l : i ≤ j)
    (w : Sends (j-i) (state x i).raw) (h : Split n (state x j) a) :
    Delayed n (state x i) a := by
  intro p f z e
  obtain ⟨_,_,_,_,a',b⟩ := sendsLater r u l e w
  obtain ⟨_,_,rfl,_,k⟩ := h.2 a'
  obtain ⟨_,d,g⟩ := b.project k
  exact ⟨_,_,_,rfl,_,_,d,g⟩

def ReturnsTo (n : Nat) (x y a b : L) :=
  (Lands n x a ∧ Flow n y b) ∨ (Flow n x a ∧ Lands n y b)

theorem ReturnsTo.live (h : ReturnsTo n x y a b) :
    (Sol x.raw ↔ Sol a.raw) ∧ (Sol y.raw ↔ Sol b.raw) := by
  have aux {a b : L} (p : Flow n a b) : Lands n a b :=
    ⟨_,zero,.nil _,by rwa [riseZero]⟩
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨p.live,(aux q).live⟩
  exact ⟨(aux p).live,q.live⟩

theorem ReturnsTo.matchUp (h : ReturnsTo n x y a b) (k : Link (Spread d) b a)
    (s : Sol b.raw) :
    ∃ u v i w, Turns i a.raw u.raw ∧ Turns i b.raw v.raw ∧ Link (Spread d) v u ∧
      Routes n (rise w x) (rise w y) (rise w u) (rise w v) := by
  have absorb (r : Rank) : join r r = r := by simp [join]
  rcases h with ⟨⟨u,r,e,p⟩,q⟩|⟨p,⟨v,r,e,q⟩⟩
  · obtain ⟨v,_,f,l,h',k'⟩ := e.backward (spreadStable d) k s
    refine ⟨_,_,_,r,k',h',l,.inr ⟨?_,_,_,.nil _,q.raise r,f.raised r⟩⟩
    simpa only [riseRise,absorb] using p.raise r
  obtain ⟨u,_,f,l,h',k'⟩ := e.forward (spreadStable d) k s
  refine ⟨_,_,_,r,k',h',l,.inl ⟨⟨_,_,.nil _,p.raise r,f.raised r⟩,?_⟩⟩
  simpa only [riseRise,absorb] using q.raise r

end Events

end RangeH.Marks.Clock
