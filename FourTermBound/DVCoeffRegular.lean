module

public import FourTermBound.DVPolarSpace
public import FourTermBound.DVWeightedSmooth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid
variable {κ : Type} {d : ℕ} {I : Box} {U : Fiber I d} {W : Kernel d}
variable {D : ℕ} {b k r : ℝ} {f : Space W κ → ℝ}

def congruent (D : ℕ) (X Y : Space W κ) (r : ℝ) : Prop :=
  ∀ s t j, ∃ a : ℤ, |X.val s t j - Y.val s t j - D*a| ≤ r

/-- Coefficient chart regularity stated only on the actual space.
The modulus is in polar coordinates (twice the cover modulus suffices). -/
structure Profile (f : Space W κ → ℝ) (D : ℕ) (b : ℝ) : Prop where
  cap : ∀ X, 0 ≤ f X ∧ f X ≤ exp b
  lip : ∀ X Y r, 0 ≤ r → congruent D X Y r → |f X - f Y| ≤ exp b*r

namespace Profile

lemma scaled_cap (h : Profile f D b) (X : Space W κ) :
    0 ≤ f X / exp b ∧ f X / exp b ≤ 1 :=
  ⟨div_nonneg (h.cap X).1 (exp_pos _).le,(div_le_one (exp_pos _)).mpr (h.cap X).2⟩

variable [Fintype κ]

lemma unpack_near {X Y : Space W κ} (hD : 0 < D)
    (h : bounds (pack D X) (pack D Y) r) : congruent D X Y (D*r) := by
  intro s t j
  obtain ⟨a,ha⟩ := h (Fintype.equivFin (κ × κ × Fin d) (s,t,j))
  rw [pack_apply,pack_apply] at ha
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨a,?_⟩
  convert mul_le_mul_of_nonneg_left ha hd.le using 1
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd]
  congr 1
  field_simp

lemma scaled_lip (h : Profile f D b) (hD : 0 < D) (hd : (D:ℝ) ≤ exp b)
    (X Y : Space W κ) (r : ℝ) (hr : 0 ≤ r) (hx : bounds (pack D X) (pack D Y) r) :
    |f X / exp b - f Y / exp b| ≤ exp b*r := by
  rw [← sub_div,abs_div,abs_of_pos (exp_pos _),div_le_iff₀' (exp_pos _)]
  have hh := h.lip X Y (D*r) (by positivity) (unpack_near hD hx)
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hr) (exp_pos _).le)

variable {α : Type} {s : Finset α} {g : α → ℂ} {X Y : α → Space W κ}

theorem compare (h : Profile f D b) (hb : 100 ≤ b) (hn : (size κ d:ℝ) ≤ b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hs : s.Nonempty) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hm : matched s g (fun i => pack D (X i)) (fun i => pack D (Y i)) b) :
    ‖cavg s (fun i => g i * f (X i)) - cavg s (fun i => g i * f (Y i))‖ ≤ exp (-(b^2)) := by
  have hc := compare_on (p:=pack D) (f:=fun x => f x / exp b) (u:=X) (v:=Y)
    hb hn h.scaled_cap (h.scaled_lip hD hd) hs hg hm
  have sc (u : α → Space W κ) :
      cavg s (fun i => g i * (f (u i):ℂ)) = (exp b:ℂ) *
        cavg s (fun i => g i * ((f (u i) / exp b:ℝ):ℂ)) := by
    rw [← cavg.mul]
    apply cavg.congr
    intro i _
    rw [Complex.ofReal_div,mul_left_comm,mul_div_cancel₀ _ (by exact_mod_cast (exp_pos b).ne')]
  rw [sc X,sc Y,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hb,power_step hb (by decide : 2 < 3),show b ≤ b^2 by nlinarith only [hb]]

end Profile
end DM
end FourTerm
