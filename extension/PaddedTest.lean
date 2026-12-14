import extension.PaddedBound
import extension.SentTransfer

/- Check both bounds at exactly the same representative. -/
namespace RangeH.Marks.Clock
open Frontier
namespace PaddedRows

theorem sentBound : SentBound (call 0) := by
  refine ⟨1,by decide,?_⟩
  intro u ins sol p s l w
  obtain ⟨i,j,b⟩ := w.1.nextEdge (by decide)
  obtain ⟨e,c⟩ := bound _ ins sol _ _ w.2.1 i j l b.1 b.2.1 b.2.2
  exact (w.2.2.2.2.2 i j b.1 b.2.1 b.2.2).1 e c

theorem separates : Closed (call 0) ∧ SentBound (call 0) ∧ ¬ ForwardBound (call 0) ∧
    ∀ y, Below (call 0) y → Below y (call 0) → H (call 0) y :=
  ⟨callClosed 0,sentBound,noBound,fun _ => sentBound.separate⟩

end PaddedRows

end RangeH.Marks.Clock
