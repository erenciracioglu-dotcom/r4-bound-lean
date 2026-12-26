module

public import FourTermBound.DVXQuadHull
public import FourTermBound.DVXCubeCauchy

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

variable {m : ℕ}

/-- A function whose products with its own shifted conjugates are, for every
shift, within `ε` of a combination of exponential phases with weights of
total at most `L`. Tests on a two-step space have this form after one
differencing; they are not in the hull of the quadratic phases. -/
def DiffHull (m : ℕ) (L ε : ℝ) (A : Pt m → ℂ) : Prop :=
  ∀ s : Pt m, ∃ (N : ℕ) (c : Fin N → ℂ) (χ : Fin N → Pt m → ℂ),
    (∑ k, ‖c k‖) ≤ L ∧ (∀ k, Phase m (χ k)) ∧
    ∀ z, ‖A z * conj (A (z + s)) - ∑ k, c k * χ k z‖ ≤ ε

/-- The product of a real function with its shift, inside a set. -/
def shiftProd (S : Finset (Pt m)) (F : Pt m → ℝ) (s z : Pt m) : ℝ :=
  if z + s ∈ S then F z * F (z + s) else 0

/-- The parallelogram sum of the shifted product. -/
def shiftQuad (S : Finset (Pt m)) (F : Pt m → ℝ) (s : Pt m) : ℝ :=
  ∑ t ∈ quads S, shiftProd S F s t.1 * shiftProd S F s t.2.1 * shiftProd S F s t.2.2 *
    shiftProd S F s (t.2.1 + t.2.2 - t.1)

/-- The differences of two points of a product of progressions. -/
def shifts (V : Progressions m) : Finset (Pt m) :=
  (Fintype.piFinset fun i : Fin m => Ioo (-(V.len i : ℤ)) (V.len i)).image
    fun j => fun i => (V.step : ℤ) * j i

lemma shifts_mem (V : Progressions m) {z e : Pt m} (hz : z ∈ V.support)
    (he : e ∈ V.support) : e - z ∈ shifts V := by
  rw [slice_image] at hz he
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  obtain ⟨k',hk',rfl⟩ := mem_image.mp he
  refine mem_image.mpr ⟨fun i => k' i - k i,Fintype.mem_piFinset.mpr fun i => ?_,?_⟩
  · have h1 : 0 ≤ k i ∧ k i < (V.len i : ℤ) := ((sliceBox V).mem k).mp hk i
    have h2 : 0 ≤ k' i ∧ k' i < (V.len i : ℤ) := ((sliceBox V).mem k').mp hk' i
    rw [mem_Ioo]
    exact ⟨by linarith only [h1.2,h2.1],by linarith only [h1.1,h2.2]⟩
  · funext i
    simp only [slicePt,Pi.sub_apply]
    ring

lemma shifts_card (V : Progressions m) : (shifts V).card ≤ 2^m * V.support.card := by
  have h1 : (shifts V).card ≤ ∏ i : Fin m, (2 * V.len i) := by
    refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    refine prod_le_prod fun i _ => ?_
    rw [Int.card_Ioo]
    omega
  have h2 : ∏ i : Fin m, (2 * V.len i) = 2^m * ∏ i : Fin m, V.len i := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [slice_card,Box.card]
  exact h1.trans_eq h2

/-- A sum over a set, written as a sum over the shifts from a fixed point. -/
lemma shift_sum {β : Type} [AddCommMonoid β] (S D : Finset (Pt m)) (z : Pt m)
    (hD : ∀ e ∈ S, e - z ∈ D) (ψ : Pt m → β) :
    ∑ e ∈ S, ψ e = ∑ s ∈ D, if z + s ∈ S then ψ (z + s) else 0 := by
  rw [← sum_filter]
  refine sum_nbij' (fun e => e - z) (fun s => z + s) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have e0 : z + (e - z) = e := by abel
    refine mem_filter.mpr ⟨hD e he,?_⟩
    show z + (e - z) ∈ S
    rw [e0]
    exact he
  · intro s hs
    exact (mem_filter.mp hs).2
  · intro e _
    show z + (e - z) = e
    abel
  · intro s _
    show z + s - z = s
    abel
  · intro e _
    show ψ e = ψ (z + (e - z))
    have e0 : z + (e - z) = e := by abel
    rw [e0]

/-- The square of a sum of `F * A` over a set, sorted by the shift. -/
lemma diff_expand (S D : Finset (Pt m)) (hD : ∀ z ∈ S, ∀ e ∈ S, e - z ∈ D)
    (F : Pt m → ℝ) (A : Pt m → ℂ) :
    (∑ v ∈ S, (F v : ℂ) * A v) * conj (∑ v ∈ S, (F v : ℂ) * A v) =
      ∑ s ∈ D, ∑ z ∈ S, (shiftProd S F s z : ℂ) * (A z * conj (A (z + s))) := by
  rw [map_sum,sum_mul_sum]
  have h1 : ∀ z ∈ S, ∑ e ∈ S, (F z : ℂ) * A z * conj ((F e : ℂ) * A e) =
      ∑ s ∈ D, if z + s ∈ S then (F z : ℂ) * A z * conj ((F (z + s) : ℂ) * A (z + s))
        else 0 :=
    fun z hz => shift_sum S D z (hD z hz) (fun e => (F z : ℂ) * A z * conj ((F e : ℂ) * A e))
  rw [sum_congr rfl h1,sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => ?_
  unfold shiftProd
  split_ifs with hzs
  · rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  · rw [Complex.ofReal_zero,zero_mul]

lemma shiftProd_abs {S : Finset (Pt m)} {F : Pt m → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ v ∈ S, |F v| ≤ M) (s : Pt m) {z : Pt m} (hz : z ∈ S) :
    |shiftProd S F s z| ≤ M^2 := by
  unfold shiftProd
  split_ifs with h
  · rw [abs_mul,sq]
    exact mul_le_mul (hF z hz) (hF _ h) (abs_nonneg _) hM
  · rw [abs_zero]
    positivity

lemma shiftQuad_nonneg (V : Progressions m) (F : Pt m → ℝ) (s : Pt m) :
    0 ≤ (4:ℝ)^m * (V.support.card : ℝ) * shiftQuad V.support F s :=
  (pow_nonneg (norm_nonneg _) 4).trans
    (slice_fourth_sum V (shiftProd V.support F s) (Phase.one m))

/-- One shift: the sum of the shifted product of `F` against the shifted
product of `A` is controlled by the parallelogram sum of the former. -/
lemma shift_estimate (V : Progressions m) (F : Pt m → ℝ) {M L ε : ℝ} {A : Pt m → ℂ}
    (hM : 0 ≤ M) (hF : ∀ v ∈ V.support, |F v| ≤ M) (hA : DiffHull m L ε A) (s : Pt m) :
    ‖∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * (A z * conj (A (z + s)))‖ ≤
      L * Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
        shiftQuad V.support F s)) + ε * M^2 * (V.support.card : ℝ) := by
  obtain ⟨N,c,χ,hc,hχ,he⟩ := hA s
  have hsplit : ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) *
      (A z * conj (A (z + s))) =
      ∑ k, c k * ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * χ k z +
      ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) *
        (A z * conj (A (z + s)) - ∑ k, c k * χ k z) := by
    have e1 : ∑ k, c k * ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * χ k z =
        ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * ∑ k, c k * χ k z := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun k _ => by ring
    rw [e1,← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  have hk : ∀ k, ‖∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * χ k z‖ ≤
      Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) * shiftQuad V.support F s)) :=
    fun k => root_four (norm_nonneg _) (slice_fourth_sum V (shiftProd V.support F s) (hχ k))
  have h1 : ‖∑ k, c k * ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * χ k z‖ ≤
      L * Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
        shiftQuad V.support F s)) := by
    calc ‖∑ k, c k * ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * χ k z‖
        ≤ ∑ k, ‖c k * ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) * χ k z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, ‖c k‖ * Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
            shiftQuad V.support F s)) := sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hk k) (norm_nonneg _)
      _ = (∑ k, ‖c k‖) * Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
            shiftQuad V.support F s)) := (sum_mul _ _ _).symm
      _ ≤ L * Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
            shiftQuad V.support F s)) := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  have h2 : ‖∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) *
      (A z * conj (A (z + s)) - ∑ k, c k * χ k z)‖ ≤ ε * M^2 * (V.support.card : ℝ) := by
    calc ‖∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) *
          (A z * conj (A (z + s)) - ∑ k, c k * χ k z)‖
        ≤ ∑ z ∈ V.support, ‖(shiftProd V.support F s z : ℂ) *
          (A z * conj (A (z + s)) - ∑ k, c k * χ k z)‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ V.support, M^2 * ε := sum_le_sum fun z hz => by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_mul (shiftProd_abs hM hF s hz) (he z) (norm_nonneg _) (by positivity)
      _ = ε * M^2 * (V.support.card : ℝ) := by
          rw [sum_const,nsmul_eq_mul]
          ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The differencing step in sum form. -/
theorem diff_sum (V : Progressions m) (F : Pt m → ℝ) {M L ε : ℝ} {A : Pt m → ℂ}
    (hM : 0 ≤ M) (hF : ∀ v ∈ V.support, |F v| ≤ M) (hA : DiffHull m L ε A) :
    ‖∑ v ∈ V.support, (F v : ℂ) * A v‖^2 ≤
      L * ∑ s ∈ shifts V, Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
        shiftQuad V.support F s)) +
      ((shifts V).card : ℝ) * (ε * M^2 * (V.support.card : ℝ)) := by
  have hD : ∀ z ∈ V.support, ∀ e ∈ V.support, e - z ∈ shifts V :=
    fun z hz e he => shifts_mem V hz he
  have h1 : ‖∑ v ∈ V.support, (F v : ℂ) * A v‖^2 =
      ‖(∑ v ∈ V.support, (F v : ℂ) * A v) * conj (∑ v ∈ V.support, (F v : ℂ) * A v)‖ := by
    rw [norm_mul,RCLike.norm_conj,sq]
  rw [h1,diff_expand V.support (shifts V) hD F A]
  calc ‖∑ s ∈ shifts V, ∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) *
        (A z * conj (A (z + s)))‖
      ≤ ∑ s ∈ shifts V, ‖∑ z ∈ V.support, (shiftProd V.support F s z : ℂ) *
        (A z * conj (A (z + s)))‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ shifts V, (L * Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
          shiftQuad V.support F s)) + ε * M^2 * (V.support.card : ℝ)) :=
        sum_le_sum fun s _ => shift_estimate V F hM hF hA s
    _ = L * ∑ s ∈ shifts V, Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
          shiftQuad V.support F s)) +
        ((shifts V).card : ℝ) * (ε * M^2 * (V.support.card : ℝ)) := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]

lemma shift_term (S : Finset (Pt m)) (F : Pt m → ℝ) (s a b c : Pt m) :
    shiftProd S F s a * shiftProd S F s b * shiftProd S F s c *
      shiftProd S F s (b + c - a) =
    if a + s ∈ S then
      (if a + s + (b - a) ∈ S ∧ a + s + (c - a) ∈ S ∧ a + s + (b + c - a - a) ∈ S then
        F a * F b * F c * F (b + c - a) *
          (F (a + s) * (F (a + s + (b - a)) * F (a + s + (c - a)) *
            F (a + s + (b + c - a - a))))
      else 0) else 0 := by
  have e1 : a + s + (b - a) = b + s := by abel
  have e2 : a + s + (c - a) = c + s := by abel
  have e3 : a + s + (b + c - a - a) = b + c - a + s := by abel
  rw [e1,e2,e3]
  unfold shiftProd
  by_cases c0 : a + s ∈ S <;> by_cases c1 : b + s ∈ S <;> by_cases c2 : c + s ∈ S <;>
    by_cases c3 : b + c - a + s ∈ S <;>
    simp only [c0,c1,c2,c3,↓reduceIte,and_self,and_true,and_false,mul_zero,zero_mul]
  ring

/-- The parallelogram sums of the shifted products, summed over the shifts,
are the sum over the 3-cubes. -/
lemma shiftQuad_sum (S D : Finset (Pt m)) (hD : ∀ z ∈ S, ∀ e ∈ S, e - z ∈ D)
    (F : Pt m → ℝ) :
    ∑ s ∈ D, shiftQuad S F s = ∑ q ∈ octs S, octReal F q := by
  unfold shiftQuad octs
  rw [sum_comm,sum_filter,sum_product]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨⟨ha,_,_⟩,_⟩ := mem_quads.mp ht
  refine Eq.trans ?_ (shift_sum S D t.1 (hD t.1 ha) (fun e =>
    if e + (t.2.1 - t.1) ∈ S ∧ e + (t.2.2 - t.1) ∈ S ∧
        e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ S then octReal F (t,e) else 0)).symm
  exact sum_congr rfl fun s _ => shift_term S F s t.1 t.2.1 t.2.2

lemma root4_pow {y : ℝ} (hy : 0 ≤ y) : (Real.sqrt (Real.sqrt y))^4 = y := by
  have e : (Real.sqrt (Real.sqrt y))^4 = ((Real.sqrt (Real.sqrt y))^2)^2 := by ring
  rw [e,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hy]

lemma diff_arith {n d kO O K Rs : ℝ} (hn : 0 < n) (hK : 1 ≤ K) (hd0 : 0 ≤ d)
    (hd : d ≤ K * n) (hk0 : 0 < kO) (hk : kO ≤ n^4) (hO : 0 ≤ O) (hR0 : 0 ≤ Rs)
    (hR : Rs^4 ≤ d^3 * (K^2 * n * O)) :
    Rs ≤ Real.sqrt (Real.sqrt (K^8 * (O / kO))) * n^2 := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hn2 : (0:ℝ) < n^2 := by positivity
  rw [← div_le_iff₀ hn2]
  refine root_four (div_nonneg hR0 hn2.le) ?_
  rw [div_pow,div_le_iff₀ (by positivity)]
  have h1 : d^3 ≤ (K*n)^3 := pow_le_pow_left₀ hd0 hd 3
  have h2 : Rs^4 ≤ K^5 * n^4 * O := by
    calc Rs^4 ≤ d^3 * (K^2 * n * O) := hR
      _ ≤ (K*n)^3 * (K^2 * n * O) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K^5 * n^4 * O := by ring
  have h3 : K^5 * n^4 * O ≤ K^8 * (O / kO) * (n^2)^4 := by
    have e : K^8 * (O / kO) * (n^2)^4 = K^8 * n^8 * O / kO := by ring
    rw [e,le_div_iff₀ hk0]
    have hK58 : K^5 ≤ K^8 := pow_le_pow_right₀ hK (by norm_num)
    calc K^5 * n^4 * O * kO ≤ K^5 * n^4 * O * n^4 :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = K^5 * (n^8 * O) := by ring
      _ ≤ K^8 * (n^8 * O) := mul_le_mul_of_nonneg_right hK58 (by positivity)
      _ = K^8 * n^8 * O := by ring
  exact h2.trans h3

/-- The slice estimate after one differencing: on a product of progressions,
the mean of a real function against a function of the class `DiffHull` is
controlled by the 3-cube average of the real function. -/
theorem diff_slice (V : Progressions m) (F : Pt m → ℝ) {M L ε : ℝ} {A : Pt m → ℂ}
    (hM : 0 ≤ M) (hF : ∀ v ∈ V.support, |F v| ≤ M) (hA : DiffHull m L ε A) :
    ‖cavg V.support (fun v => (F v : ℂ) * A v)‖ ≤
      Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε) := by
  obtain ⟨N0,c0,χ0,hc0,_,he0⟩ := hA 0
  have hL : 0 ≤ L := (sum_nonneg fun k _ => norm_nonneg (c0 k)).trans hc0
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he0 0)
  have hS := V.present
  have hn : (0:ℝ) < V.support.card := by exact_mod_cast card_pos.mpr hS
  have hk0 : (0:ℝ) < (octs V.support).card := by
    exact_mod_cast card_pos.mpr (octs_nonempty hS)
  have hk : ((octs V.support).card : ℝ) ≤ (V.support.card : ℝ)^4 := by
    exact_mod_cast octs_card_le V.support
  have hd0 : (0:ℝ) ≤ (shifts V).card := Nat.cast_nonneg _
  have hd : ((shifts V).card : ℝ) ≤ (2:ℝ)^m * (V.support.card : ℝ) := by
    exact_mod_cast shifts_card V
  have hK : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have h4 : (4:ℝ)^m = ((2:ℝ)^m)^2 := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have hD : ∀ z ∈ V.support, ∀ e ∈ V.support, e - z ∈ shifts V :=
    fun z hz e he => shifts_mem V hz he
  have hO : 0 ≤ ∑ q ∈ octs V.support, octReal F q := by
    have h := mul_nonneg (octMean_nonneg V F) hk0.le
    rwa [octMean,avg,div_mul_cancel₀ _ hk0.ne'] at h
  have hT := diff_sum V F hM hF hA
  have hRs0 : 0 ≤ ∑ s ∈ shifts V, Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
      shiftQuad V.support F s)) := sum_nonneg fun s _ => Real.sqrt_nonneg _
  have hR4 : (∑ s ∈ shifts V, Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
      shiftQuad V.support F s)))^4 ≤ ((shifts V).card : ℝ)^3 *
      (((2:ℝ)^m)^2 * (V.support.card : ℝ) * ∑ q ∈ octs V.support, octReal F q) := by
    refine (sum_fourth_le (shifts V) _).trans_eq ?_
    congr 1
    rw [← shiftQuad_sum V.support (shifts V) hD F,mul_sum,← h4]
    exact sum_congr rfl fun s _ => root4_pow (shiftQuad_nonneg V F s)
  have hRs := diff_arith hn hK hd0 hd hk0 hk hO hRs0 hR4
  have hroot : Real.sqrt (Real.sqrt (((2:ℝ)^m)^8 *
      ((∑ q ∈ octs V.support, octReal F q) / ((octs V.support).card : ℝ)))) =
      (octRoot V F)^2 := by
    have e8 : (((2:ℝ)^m))^8 = ((4:ℝ)^m)^4 := by
      rw [h4]
      ring
    rw [octRoot,Real.sq_sqrt (Real.sqrt_nonneg _),e8]
    rfl
  rw [hroot] at hRs
  have hn2 : (0:ℝ) < (V.support.card : ℝ)^2 := by positivity
  have hsq : ‖cavg V.support (fun v => (F v : ℂ) * A v)‖^2 ≤
      L * (octRoot V F)^2 + (2:ℝ)^m * ε * M^2 := by
    rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_pow,
      div_le_iff₀ hn2]
    calc ‖∑ v ∈ V.support, (F v : ℂ) * A v‖^2
        ≤ L * ∑ s ∈ shifts V, Real.sqrt (Real.sqrt ((4:ℝ)^m * (V.support.card : ℝ) *
            shiftQuad V.support F s)) +
          ((shifts V).card : ℝ) * (ε * M^2 * (V.support.card : ℝ)) := hT
      _ ≤ L * ((octRoot V F)^2 * (V.support.card : ℝ)^2) +
          ((2:ℝ)^m * (V.support.card : ℝ)) * (ε * M^2 * (V.support.card : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hRs hL)
            (mul_le_mul_of_nonneg_right hd (by positivity))
      _ = (L * (octRoot V F)^2 + (2:ℝ)^m * ε * M^2) * (V.support.card : ℝ)^2 := by ring
  have hoR : 0 ≤ octRoot V F := Real.sqrt_nonneg _
  have hx : (Real.sqrt L)^2 = L := Real.sq_sqrt hL
  have hy : (Real.sqrt ((2:ℝ)^m * ε))^2 = (2:ℝ)^m * ε := Real.sq_sqrt (by positivity)
  have hrhs : 0 ≤ Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε) :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hoR) (mul_nonneg hM (Real.sqrt_nonneg _))
  have hcross : 0 ≤ 2 * (Real.sqrt L * octRoot V F) * (M * Real.sqrt ((2:ℝ)^m * ε)) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hoR))
      (mul_nonneg hM (Real.sqrt_nonneg _))
  have hexp : (Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε))^2 =
      L * (octRoot V F)^2 + (2:ℝ)^m * ε * M^2 +
        2 * (Real.sqrt L * octRoot V F) * (M * Real.sqrt ((2:ℝ)^m * ε)) := by
    calc (Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε))^2
        = (Real.sqrt L)^2 * (octRoot V F)^2 + (Real.sqrt ((2:ℝ)^m * ε))^2 * M^2 +
          2 * (Real.sqrt L * octRoot V F) * (M * Real.sqrt ((2:ℝ)^m * ε)) := by ring
      _ = L * (octRoot V F)^2 + (2:ℝ)^m * ε * M^2 +
          2 * (Real.sqrt L * octRoot V F) * (M * Real.sqrt ((2:ℝ)^m * ε)) := by rw [hx,hy]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs (by norm_num : (2:ℕ) ≠ 0)).mp ?_
  rw [hexp]
  linarith only [hsq,hcross]

end DX
end FourTerm
