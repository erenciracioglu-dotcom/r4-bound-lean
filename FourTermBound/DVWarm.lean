module

public import FourTermBound.DVState
public import FourTermBound.DVRank

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


def target (c g : ℝ) := (1-c/20)*g
def complexity (g₀ : ℝ) := max 2 (log (2/g₀))
def fmt (C : ℕ) (L : ℝ) (a b : ℕ) : ℝ := C * L ^ a * log (2*L) ^ b

structure Large (p C : ℕ) (c δ : ℝ) : Prop extends Ready p c where
  threshold : 256 ≤ p
  constant : C ≤ p
  disc : exp (-(p:ℝ)/4) ≤ c/20
  margin : exp (-(p:ℝ)/4) ≤ δ/8
  internal : δ ≤ 1/2

variable {p C m : ℕ} {c δ g L : ℝ}

lemma pay_from {a : ℝ} (ha : 0 < a) :
    ∃ q : ℕ, ∀ p ≥ q, exp (-(p:ℝ)/4) ≤ a := by
  obtain ⟨q,hq⟩ := exists_nat_gt (-4*log a)
  refine ⟨q,fun p hp => ?_⟩
  rw [← le_log_iff_exp_le ha]
  linarith only [hq, Nat.cast_le (α := ℝ) |>.mpr hp]

lemma large_from (C : ℕ) (hc : 0 < c) (hc' : c ≤ 1/4) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ q : ℕ, ∀ p ≥ q, Large p C c δ := by
  obtain ⟨i,hi⟩ := ready_from hc hc'
  obtain ⟨j,hj⟩ := pay_from (show 0 < c/20 by positivity)
  obtain ⟨k,hk⟩ := pay_from (show 0 < δ/8 by positivity)
  refine ⟨i+j+k+256+C, fun p hp =>
    ⟨hi p (by omega),by omega,by omega,hj p (by omega),hk p (by omega),hδ'⟩⟩

lemma Large.target_bounds (h : Large p C c δ) (hg : 0 < g) (hg' : g < 1)
    (hlo : -(p:ℝ)/4 ≤ log g) :
    exp (-(p:ℝ)/2) ≤ target c g ∧ target c g < 1 := by
  have h₁ : exp (-(p:ℝ)/4) ≤ g := (le_log_iff_exp_le hg).mp hlo
  have h₂ : exp (-(p:ℝ)/4) ≤ 1-c/20 := by linarith only [h.disc,h.small]
  constructor
  · rw [show -(p:ℝ)/2 = -(p:ℝ)/4 + -(p:ℝ)/4 by ring, exp_add]
    exact mul_le_mul h₂ h₁ (exp_pos _).le ((exp_pos _).le.trans h₂)
  · exact lt_of_le_of_lt (mul_le_of_le_one_left hg.le (by linarith only [h.pos])) hg'

lemma Large.allowance (h : Large p C c δ) {t : ℝ} (ht : exp (-(p:ℝ)/2) ≤ t) :
    exp (-((p:ℝ)^2)) ≤ δ*t/8 := by
  have hs : -((p:ℝ)^2) ≤ -(p:ℝ)/4 + -(p:ℝ)/2 := by
    nlinarith only [param_large h.large]
  apply (exp_monotone hs).trans
  rw [exp_add, ← div_mul_eq_mul_div]
  exact mul_le_mul h.margin ht (exp_pos _).le ((exp_pos _).le.trans h.margin)

lemma complexity_lower (t : ℝ) : 2 ≤ complexity t := le_max_left _ _

lemma complexity_upper (hp : 100 ≤ p) {t : ℝ} (ht : exp (-(p:ℝ)/2) ≤ t) :
    complexity t ≤ (p:ℝ) := by
  have ht' := (exp_pos _).trans_le ht
  have hl := (le_log_iff_exp_le ht').mpr ht
  rw [complexity,max_le_iff, log_div (by norm_num) ht'.ne']
  constructor <;> linarith only [param_large hp,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma log_twice (h : 2 ≤ L) : 0 ≤ log (2*L) ∧ log (2*L) ≤ L := by
  have h₀ : 0 < L := by linarith
  refine ⟨log_nonneg (by linarith),?_⟩
  rw [log_mul (by norm_num) h₀.ne']
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), log_le_sub_one_of_pos h₀]

lemma fmt_bound (hp : 100 ≤ p) (hc : C ≤ p) (hl : 2 ≤ L) (hu : L ≤ p)
    {a b e : ℕ} (he : 1+a+b ≤ e) : fmt C L a b ≤ (p:ℝ)^e := by
  have h := log_twice hl
  have h₀ : 0 ≤ L := by linarith only [hl]
  calc
    _ ≤ (p:ℝ) * (p:ℝ)^a * (p:ℝ)^b :=
      mul_le_mul (mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_left₀ h₀ hu a)
        (pow_nonneg h₀ _) (Nat.cast_nonneg p))
        (pow_le_pow_left₀ h.1 (h.2.trans hu) b) (pow_nonneg h.1 _) (by positivity)
    _ = (p:ℝ)^(1+a+b) := by rw [pow_add, pow_add, pow_one]
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [param_large hp]) he

lemma warm_growth (hp : 100 ≤ p) (hc : C ≤ p) (hm : m ≤ p^700)
    (hl : 2 ≤ L) (hu : L ≤ p) :
    (C:ℝ)*(2+m+L)^(10^11:ℕ) ≤ B p := by
  have h₀ : 1 ≤ (p:ℝ) := by linarith only [param_large hp]
  have h₁ : (m:ℝ) ≤ (p:ℝ)^700 := by exact_mod_cast hm
  have h₂ : (p:ℝ) ≤ (p:ℝ)^700 := le_self_pow₀ h₀ (by decide)
  have h₃ : 2+m+L ≤ (p:ℝ)^701 := by
    rw [show (701:ℕ) = 700+1 from rfl, pow_succ (p:ℝ) 700]
    linarith only [param_large hp,h₁,h₂,hu,mul_le_mul_of_nonneg_left (param_large hp)
      (by positivity : 0 ≤ (p:ℝ)^700)]
  have h₄ : 0 ≤ 2+m+L := by linarith only [hl, Nat.cast_nonneg (α := ℝ) m]
  apply (mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_left₀ h₄ h₃ _)
    (pow_nonneg h₄ _) (Nat.cast_nonneg p)).trans
  rw [← pow_mul, mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ h₀ (by decide : 701*(10^11:ℕ)+1 ≤ 10^14)

end FourTerm
