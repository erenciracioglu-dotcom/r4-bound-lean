module

public import FourTermBound.DVXShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DX
variable {Ω P : Type} [Fintype Ω]

/-- The inner product of two complex functions for the uniform mean. -/
def ip (f g : Ω → ℂ) : ℂ := cavg univ fun x => f x * conj (g x)

/-- The mean square of a complex function. -/
def mass (f : Ω → ℂ) : ℝ := avg univ fun x => ‖f x‖^2

lemma mass_nonneg (f : Ω → ℂ) : 0 ≤ mass f := avg.nonneg fun _ _ => sq_nonneg _

lemma ip_cs (f g : Ω → ℂ) : ‖ip f g‖ ≤ sqrt (mass f) * sqrt (mass g) := by
  unfold ip mass
  refine le_trans (cavg.norm_le_avg _ _) ?_
  refine (avg.congr fun x _ => ?_).trans_le
    (cs_avg univ (fun x => ‖f x‖^2) (fun x => ‖g x‖^2) (fun _ _ => sq_nonneg _)
      (fun _ _ => sq_nonneg _))
  show ‖f x * conj (g x)‖ = sqrt (‖f x‖^2) * sqrt (‖g x‖^2)
  rw [norm_mul,Complex.norm_conj,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

lemma ip_self (f : Ω → ℂ) : ip f f = (mass f:ℂ) := by
  unfold ip mass
  rw [← cavg.cast]
  exact cavg.congr fun x _ => by rw [Complex.mul_conj',Complex.ofReal_pow]

lemma ip_conj (f g : Ω → ℂ) : ip g f = conj (ip f g) := by
  unfold ip
  rw [← cavg.star]
  refine cavg.congr fun x _ => ?_
  show g x * conj (f x) = conj (f x * conj (g x))
  rw [map_mul,Complex.conj_conj,mul_comm]

lemma ip_norm_comm (f g : Ω → ℂ) : ‖ip f g‖ = ‖ip g f‖ := by
  rw [ip_conj g f,Complex.norm_conj]

lemma ip_comb_right (f : Ω → ℂ) (L : Finset P) (c : P → ℂ) (g : P → Ω → ℂ) :
    ip f (fun x => ∑ a ∈ L, c a * g a x) = ∑ a ∈ L, conj (c a) * ip f (g a) := by
  unfold ip
  have e : (fun x => f x * conj (∑ a ∈ L, c a * g a x)) =
      fun x => ∑ a ∈ L, conj (c a) * (f x * conj (g a x)) := by
    funext x
    rw [map_sum,mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [map_mul]
      ring
  rw [e,DG.Pairing.interchange]
  exact sum_congr rfl fun a _ => cavg.mul _ _ _

lemma ip_comb_left (f : Ω → ℂ) (L : Finset P) (c : P → ℂ) (g : P → Ω → ℂ) :
    ip (fun x => ∑ a ∈ L, c a * g a x) f = ∑ a ∈ L, c a * ip (g a) f := by
  unfold ip
  have e : (fun x => (∑ a ∈ L, c a * g a x) * conj (f x)) =
      fun x => ∑ a ∈ L, c a * (g a x * conj (f x)) := by
    funext x
    rw [sum_mul]
    exact sum_congr rfl fun a _ => mul_assoc _ _ _
  rw [e,DG.Pairing.interchange]
  exact sum_congr rfl fun a _ => cavg.mul _ _ _

/-- A large-sieve inequality for nearly orthogonal functions: if the listed
functions have mean square at most one and pairwise inner products at most
`ε`, then the squares of their inner products with a function of mean
square at most one sum to at most `1 + ε * (number of functions)`. -/
lemma nearly_orthogonal (I : Ω → ℂ) (g : P → Ω → ℂ) (L : Finset P) (c : P → ℂ) {ε : ℝ}
    (hc : ∀ a ∈ L, c a = ip I (g a)) (hI : mass I ≤ 1) (hg : ∀ a ∈ L, mass (g a) ≤ 1)
    (hε : 0 ≤ ε) (hsep : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ‖ip (g a) (g b)‖ ≤ ε) :
    ∑ a ∈ L, ‖c a‖^2 ≤ 1 + ε * L.card := by
  have hT0 : 0 ≤ ∑ a ∈ L, ‖c a‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm0 := mass_nonneg (fun x => ∑ a ∈ L, c a * g a x)
  have h1 : ip I (fun x => ∑ a ∈ L, c a * g a x) = ((∑ a ∈ L, ‖c a‖^2 : ℝ) : ℂ) := by
    rw [ip_comb_right,Complex.ofReal_sum]
    exact sum_congr rfl fun a ha => by
      rw [← hc a ha,Complex.conj_mul',Complex.ofReal_pow]
  have h2 : ∑ a ∈ L, ‖c a‖^2 ≤ sqrt (mass (fun x => ∑ a ∈ L, c a * g a x)) := by
    have h := ip_cs I (fun x => ∑ a ∈ L, c a * g a x)
    rw [h1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT0] at h
    exact h.trans (mul_le_of_le_one_left (sqrt_nonneg _) (Real.sqrt_le_one.mpr hI))
  have hFF : ((mass (fun x => ∑ a ∈ L, c a * g a x) : ℝ) : ℂ) =
      ∑ a ∈ L, ∑ b ∈ L, c a * (conj (c b) * ip (g a) (g b)) := by
    rw [← ip_self,ip_comb_left]
    exact sum_congr rfl fun a _ => by rw [ip_comb_right,mul_sum]
  have hn : mass (fun x => ∑ a ∈ L, c a * g a x) =
      ‖((mass (fun x => ∑ a ∈ L, c a * g a x) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm0]
  have hbound : mass (fun x => ∑ a ∈ L, c a * g a x) ≤
      ∑ a ∈ L, ‖c a‖ * ∑ b ∈ L, ‖c b‖ * ‖ip (g a) (g b)‖ := by
    rw [hn,hFF]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a _
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    exact le_of_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])
  have hrow (a : P) (ha : a ∈ L) :
      ∑ b ∈ L, ‖c b‖ * ‖ip (g a) (g b)‖ ≤ ‖c a‖ + ε * ∑ b ∈ L, ‖c b‖ := by
    rw [← add_sum_erase L _ ha]
    apply add_le_add
    · rw [ip_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg a ha)
    · rw [mul_sum]
      refine (sum_le_sum fun b hb => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset a L)
          fun b _ _ => mul_nonneg hε (norm_nonneg _))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hsep a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm) (norm_nonneg _)
  have hS : (∑ a ∈ L, ‖c a‖)^2 ≤ L.card * ∑ a ∈ L, ‖c a‖^2 := by
    have h := sum_mul_sq_le_sq_mul_sq L (fun a => ‖c a‖) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h
    exact h.trans_eq (mul_comm _ _)
  have e : ∑ a ∈ L, ‖c a‖ * (‖c a‖ + ε * ∑ b ∈ L, ‖c b‖) =
      (∑ a ∈ L, ‖c a‖^2) + ε * (∑ a ∈ L, ‖c a‖)^2 := by
    rw [show (∑ a ∈ L, ‖c a‖ * (‖c a‖ + ε * ∑ b ∈ L, ‖c b‖)) =
      ∑ a ∈ L, (‖c a‖^2 + ‖c a‖ * (ε * ∑ b ∈ L, ‖c b‖)) from
        sum_congr rfl fun a _ => by ring,sum_add_distrib,← sum_mul]
    ring
  have hmass : mass (fun x => ∑ a ∈ L, c a * g a x) ≤
      (∑ a ∈ L, ‖c a‖^2) + ε * (L.card * ∑ a ∈ L, ‖c a‖^2) := by
    apply hbound.trans
    apply (sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (hrow a ha) (norm_nonneg _)).trans
    rw [e]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hS hε) _
  have h3 := pow_le_pow_left₀ hT0 h2 2
  rw [Real.sq_sqrt hm0] at h3
  have h4 := h3.trans hmass
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ∑ a ∈ L, ‖c a‖^2 := by
    linarith only [hcon,mul_nonneg hε (Nat.cast_nonneg L.card)]
  have h5 := mul_lt_mul_of_pos_left hcon hpos
  rw [sq] at h4
  linarith only [h4,h5]

/-- The listed functions have pairwise inner products below `ε`. -/
def Separated (g : P → Ω → ℂ) (ε : ℝ) (L : Finset P) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ‖ip (g a) (g b)‖ < ε

/-- Anchors. Among functions of mean square at most one that each
correlate at level `τ` with one function of mean square at most one, there
is a list of at most `2/τ^2` of them such that every one of the functions
has an inner product of size at least `τ^2/2` with a listed one. -/
theorem anchors (I : Ω → ℂ) (g : P → Ω → ℂ) (S : Finset P) {τ : ℝ} (hτ : 0 < τ)
    (hI : mass I ≤ 1) (hg : ∀ p ∈ S, mass (g p) ≤ 1)
    (hS : ∀ p ∈ S, τ ≤ ‖ip I (g p)‖) :
    ∃ L ⊆ S, (L.card:ℝ) * τ^2 ≤ 2 ∧ ∀ p ∈ S, ∃ a ∈ L, τ^2/2 ≤ ‖ip (g p) (g a)‖ := by
  obtain ⟨L,hL,hmax⟩ := exists_max_image (S.powerset.filter (Separated g (τ^2/2))) card
    ⟨∅,mem_filter.mpr ⟨empty_mem_powerset S,fun a ha => absurd ha (by simp)⟩⟩
  have hsub : L ⊆ S := mem_powerset.mp (mem_filter.mp hL).1
  have hgood : Separated g (τ^2/2) L := (mem_filter.mp hL).2
  refine ⟨L,hsub,?_,?_⟩
  · have h := nearly_orthogonal I g L (fun a => ip I (g a)) (fun _ _ => rfl) hI
      (fun a ha => hg a (hsub ha)) (by positivity : 0 ≤ τ^2/2)
      (fun a ha b hb hab => (hgood a ha b hb hab).le)
    have hlow : (L.card:ℝ) * τ^2 ≤ ∑ a ∈ L, ‖ip I (g a)‖^2 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun a ha => pow_le_pow_left₀ hτ.le (hS a (hsub ha)) 2
    linarith only [h,hlow]
  · intro p hp
    by_cases hpL : p ∈ L
    · refine ⟨p,hpL,?_⟩
      rw [ip_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
      have h1 := (hS p hp).trans (ip_cs I (g p))
      have h2 : sqrt (mass I) * sqrt (mass (g p)) ≤ sqrt (mass (g p)) :=
        mul_le_of_le_one_left (sqrt_nonneg _) (Real.sqrt_le_one.mpr hI)
      have h3 := pow_le_pow_left₀ hτ.le (h1.trans h2) 2
      rw [Real.sq_sqrt (mass_nonneg _)] at h3
      linarith only [h3,sq_nonneg τ]
    · by_contra hcon
      push Not at hcon
      have hins : insert p L ∈ S.powerset.filter (Separated g (τ^2/2)) := by
        rw [mem_filter,mem_powerset]
        refine ⟨insert_subset hp hsub,?_⟩
        intro a ha b hb hab
        rw [mem_insert] at ha hb
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · exact absurd rfl hab
          · exact hcon b hb
        · rcases hb with rfl | hb
          · rw [ip_norm_comm]
            exact hcon a ha
          · exact hgood a ha b hb hab
      exact absurd (hmax _ hins) (not_le.mpr (card_lt_card (ssubset_insert hpL)))

end DX
end FourTerm
