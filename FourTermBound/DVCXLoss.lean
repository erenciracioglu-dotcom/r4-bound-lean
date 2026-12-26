module

public import FourTermBound.DVCXRatio
public import FourTermBound.DVCXAngle

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

variable {w : Fin m → Vec m → ℝ} {q : Vec m → ℝ}

lemma angles_point (hw : ∀ i, Ratio (w i) n) (hu : 0 < u)
    (hc : 0 ≤ C) (x : Vec m) (hq : ∀ i, w i x^2 ≤ q x)
    (hn : 0 ≤ q x) (hd : 1 ≤ C * ∑ i, ∑ j, |partD j (w i) x|) :
    1 - q x / (u^2 + q x) ≤ C*u * ∑ i, ∑ j, |partD j (angle u (w i)) x| := by
  have hpos : 0 < u^2 + q x := by positivity
  have he : 1 - q x / (u^2 + q x) = u^2/(u^2 + q x)*1 := by field_simp; ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ u^2/(u^2+q x))).trans
  rw [← mul_assoc,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [angle_part (hw i).smooth hu,abs_mul,abs_of_pos (by positivity : 0 < u/(u^2+w i x^2)),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ u^2 / (u^2+w i x^2) * C := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact hq i)) hc
    _ = _ := by ring

lemma sum_int (F : Fin m → Vec m → ℝ) (hc : ∀ i, Continuous (F i))
    (hh : ∀ i, (∫ x, F i x ∂cubeLaw m) ≤ C) :
    (∫ x, ∑ i, F i x ∂cubeLaw m) ≤ m*C := by
  rw [integral_finsetSum _ (fun i _ => cube_int (hc i))]
  simpa using sum_le_sum (s:=univ) (fun i _ => hh i)

theorem angles_loss (hw : ∀ i, Ratio (w i) n) (hu : 0 < u) (hc : 0 ≤ C)
    (hq : ∀ i x, w i x^2 ≤ q x) (hn : ∀ x, 0 ≤ q x) (hs : Continuous q)
    (hd : ∀ x, 1 ≤ C * ∑ i, ∑ j, |partD j (w i) x|) :
    (∫ x, 1 - q x / (u^2 + q x) ∂cubeLaw m) ≤ C*u * (m*(m*(2*2*2^(n+n)))) := by
  let G i j x := |partD j (angle u (w i)) x|
  have hG (i j : Fin m) : Continuous (G i j) :=
    (part_cont (angle_smooth (hw i).smooth u) j).abs
  have hsum (i : Fin m) : Continuous (fun x => ∑ j, G i j x) := continuous_finsetSum _ fun j _ => hG i j
  have hi : Integrable (fun x => 1 - q x / (u^2 + q x)) (cubeLaw m) :=
    cube_int (continuous_const.sub (hs.div (continuous_const.add hs)
      (fun x => (show 0 < u^2 + q x by have := hn x; positivity).ne')))
  apply (integral_mono hi (cube_int (continuous_const.mul (continuous_finsetSum _ fun i _ => hsum i)))
    (fun x => angles_point hw hu hc x (fun i => hq i x) (hn x) (hd x))).trans
  simp only [Pi.mul_apply,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C*u)
  apply sum_int _ hsum
  intro i
  exact sum_int _ (hG i) fun j => ((hw i).control.angle (hw i).smooth hu).cube
    (angle_smooth (hw i).smooth u) (angle_bound _ _) j

end CX
end FourTerm
