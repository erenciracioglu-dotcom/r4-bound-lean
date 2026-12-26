module

public import FourTermBound.DVDGSmallPart

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

variable {E : Padded I → ℂ} {V : DI.Sample.Path I.n J.n} {v : Pt I.n → ℝ}
  {e : DI.Sample.Path I.n J.n → ℝ} {T : Vec d → ℂ} {u : Pt k}

lemma Approx.probe (ha : Approx I b (v ∘ unpad I) Q H E) (hr : Ranges I J N U b)
    (hp : V ∈ (rule I J.n U).nodes) (ht : ∀ y, ‖a y‖ ≤ 1)
    (he : ‖cavg J.sites (fun y => onGroup H (pad I (site V y)) * a y)‖ ≤ r) :
    ‖probeAverage J (realInput v-Q.approx) V a‖ ≤ exp (b^18)*r + traceError J E V := by
  have h : probeAverage J (realInput v-Q.approx) V a =
      (exp (b^18):ℂ) * cavg J.sites (fun y => onGroup H (pad I (site V y)) * a y) +
      cavg J.sites (fun y => E (pad I (site V y)) * a y) := by
    rw [← cavg.mul,← cavg.add]
    apply cavg.congr
    intro y hy
    have eq := ha.eqn (pad I (site V y))
    rw [Function.comp_apply,centered (path_strict hr hp hy)] at eq
    rw [Pi.sub_apply,realInput,eq,add_mul,mul_assoc]
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply add_le_add (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  apply (cavg.norm_le_avg _ _).trans
  exact avg.mono fun y _ => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (ht y)

lemma mode_cap (ht : DJ.Mode F b u T) (g : Orbit n d k) (y : Pt n) :
    ‖DJ.modeValue g u T y‖ ≤ 1 := by
  rw [DJ.modeValue,norm_mul,wave.norm,mul_one]
  exact ht.cap _

end DG
end FourTerm
