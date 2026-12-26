module

public import FourTermBound.DVChartCode
public import FourTermBound.DVWordOps

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


variable {χ : Type} [Fintype γ] {S : RealAxes W γ} {M : Matrix γ γ ℝ}

namespace Code
variable (K : Code S M χ) {α ι σ : Type} [Fintype α] [Fintype ι]

lemma read_base (c : α → ℤ) (v : α → Vec d) (z : α → χ → ℤ) (b : α → γ → ℤ) :
    readR c (fun i => K.base (v i) (z i) (b i)) =
      K.base (readR c v) (readZ c z) (readZ c b) := by
  have hm : readR c (fun i => M.mulVec (lift (b i))) = M.mulVec (lift (readZ c b)) := by
    rw [read_lift]
    exact read_linear c M.mulVecLin _
  unfold base
  rw [readR_add,readR_add,hm,read_linear,read_linear,read_lift c z]

def offset (words : σ → ι → χ → ℤ) (s : σ) (p : ι × γ) :=
  K.drift (lift (words s p.1)) p.2

def insideAt (S : RealAxes W γ) (v : ι → Vec d) (p : ι × γ) := S.coords (v p.1) p.2

omit [Fintype α] in
lemma read_offset (s : σ) (words : σ → ι → χ → ℤ) (v : ι → Vec d)
    (c : ι → ℤ) :
    readR c (fun k => S.coords (v k) + K.drift (lift (words s k))) =
      S.coords (readR c v) + K.drift (lift (readZ c (words s))) := by
  rw [readR_add,read_linear,read_linear,read_lift]

end Code
end DL
end FourTerm
