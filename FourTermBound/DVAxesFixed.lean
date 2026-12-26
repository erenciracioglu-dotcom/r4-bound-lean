module

public import FourTermBound.DVAxesPolar
public import FourTermBound.DVDeckBlock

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


namespace RealAxes
variable (S : RealAxes W γ)

lemma read_value (q : Mono n × γ → ℝ) (w : Var n → ℤ) (k : Fin d) :
    readAt (S.polarize q).val w k / 2 =
      S.embed (fun i => ∑ m, (atMono w m:ℝ) * q (m,i)) k := by
  have he : (fun i => ∑ m, (atMono w m:ℝ) * q (m,i)) =
      ∑ m, (atMono w m:ℝ) • (fun i => q (m,i)) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [read_ordinary,he,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun m _ => by rw [S.ordinary_polarize,map_smul]; rfl

theorem fixed {q : Mono n × γ → ℝ} {X : Table n j}
    (h : ∀ i, (real (quadratics X)).mulVec (Block.take q i) = 0) :
    Fixed (S.polarize q) (hom (rows X)) := by
  intro s
  funext k
  have he : (fun i => ∑ m, (atMono (vertex (hom (rows X)) s) m:ℝ)*q (m,i)) = 0 := by
    funext i
    change ∑ m, _ * Block.take q i m = _
    rw [at_face,h]
    simp
  have ht := S.read_value q (vertex (hom (rows X)) s) k
  rw [he,map_zero,Pi.zero_apply] at ht
  exact (div_eq_zero_iff.mp ht).resolve_right (by norm_num)

end RealAxes
end DL
end FourTerm
