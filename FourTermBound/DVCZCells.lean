module

public import FourTermBound.DVCZStop

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth Grid
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G} {z v : Vec m}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

def total (A C : Finset G) (F : G → ℝ) := ∑ x ∈ A, ∑ y ∈ C, F (x+y)
def node (A C : Finset G) (b : ℝ) (F : G → ℝ) := total A C F / b^2
def hits (A C : Finset G) (s : G) := ∑ y ∈ C, flag (s-y ∈ A)
def joint (μ : Law G) (A C : Finset G) (b : ℝ) (F : G → ℝ) :=
  μ.mean fun s => hits A C s * F s / b

omit [Fintype G] in
lemma total_swap (A C : Finset G) (F : G → ℝ) : total A C F = total C A F := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [add_comm]

lemma total_eq (A C : Finset G) (F : G → ℝ) :
    total A C F = ∑ s, hits A C s * F s := by
  simp only [total,hits,sum_mul]
  rw [sum_comm,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro y _
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun s => flag (s-y ∈ A)*F s)]
  simpa only [Equiv.coe_addRight,add_sub_cancel_right] using (sum_on A (fun x => F (x+y))).symm

lemma joint_eq (μ : Law G) (A C : Finset G) (b : ℝ) (F : G → ℝ) :
    joint μ A C b F = total A C (fun s => μ.prob s * F s) / b := by
  simp only [joint,Law.mean,total_eq,sum_div,mul_div_assoc',mul_left_comm (μ.prob _)]

lemma joint_swap (μ : Law G) (A C : Finset G) (b : ℝ) (F : G → ℝ) :
    joint μ A C b F = joint μ C A b F := by rw [joint_eq,joint_eq,total_swap]

omit [Fintype G] in
lemma node_swap (A C : Finset G) (b : ℝ) (F : G → ℝ) :
    node A C b F = node C A b F := by rw [node,node,total_swap]

lemma hits_conv (A C : Finset G) (s : G) :
    conv (mass A) (mass C) s = hits A C s / size A / size C := by
  unfold conv ShiftRoth.mass hits
  rw [← sum_on C (fun y => flag (s-y ∈ A)),sum_div,sum_div]
  exact sum_congr rfl fun _ _ => by ring

lemma joint_normal (μ : Law G) (ha : A.Nonempty) (hc : C.Nonempty)
    (hb : 0 < b) (F : G → ℝ) :
    joint μ A C b F = (size A/b * (size C/b)) *
      μ.mean (fun x => localWeight A C b x * F x) := by
  rw [← Law.left]
  have ha' := size_pos.mpr ha
  have hc' := size_pos.mpr hc
  apply congrArg μ.mean
  ext x
  rw [localWeight,hits_conv]
  field_simp

lemma Usual.done (h : Usual A C U b c t n)
    (hu : U.Nonempty) (hμ : μ.Near U τ) (ha : A.Nonempty) (hC : C.Nonempty)
    (hb : 0 < b) (hd : b/size A ≤ D) (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ E)
    (hc : 1/2 ≤ c) (hc' : c ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/100)
    (hp : 1+50*t ≤ β) (hm : μ.pair.mean f ≤ 1+t)
    (hx : (D*E+β)*(4*(1/2)^n + 3*τ) ≤ t) :
    joint μ.pair A C b (fun x => f x-β) ≤ 0 := by
  have h₁ := (div_nonneg hb.le (size_nonneg _)).trans hd
  have h₂ := (hf 0).trans (he _)
  have h₃ : 0 ≤ β := by linarith
  rw [joint_normal μ.pair ha hC hb]
  apply mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_nonneg (size_nonneg _) hb.le) (div_nonneg (size_nonneg _) hb.le))
  exact stopped hb.le hC hd hf he hc hc' ht ht' hp hm
    ((mul_le_mul_of_nonneg_left (h.pair hu hμ) (by positivity)).trans hx)

end CZ
end FourTerm
