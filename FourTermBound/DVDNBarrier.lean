module

public import FourTermBound.DVDNCoreTest
public import FourTermBound.DVDNRegionMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

lemma barrier_one (call : Call p C δ w t I f U) {i : Pt I.n}
    (hi : Near U.centered i (inner (FourTerm.gap p) w)) : barrier p w U i = 1 := by
  apply screen_flat ((exp_pos _).trans_le call.forecast.gapLo)
  intro j
  obtain ⟨z,hz⟩ := hi j
  simp only [Fiber.centered,Quad.minus_eval] at hz
  rw [DM.read,arg,Pi.sub_apply,value,abs_div,abs_of_pos call.width,div_le_iff₀ call.width]
  exact (Pack.residual_le _ z).trans hz

lemma barrier_cap (call : Call p C δ w t I f U) (i : Pt I.n) :
    0 ≤ barrier p w U i ∧ barrier p w U i ≤ region p w U i := by
  have hh := screen_cap p (DM.read w U.ctr (value U.C i))
  refine ⟨hh.1,?_⟩
  by_cases h : barrier p w U i = 0
  · exact h.le.trans (region_range _ _ _ _).1
  have hi : Near U.centered i (outer (FourTerm.gap p) w) := by
    intro j
    have he := screen_stop ((exp_pos _).trans_le call.forecast.gapLo) h j
    rw [DM.read,arg,Pi.sub_apply,value,abs_div,abs_of_pos call.width,div_le_iff₀ call.width] at he
    exact ⟨nearest ((U.C j).eval i-U.ctr j),by rw [Fiber.centered,Quad.minus_eval];exact he⟩
  rw [region,ite_eq_left hi]
  exact hh.2

lemma large_prices (call : Call p C δ w t I f U) :
    DM.Prices d I.n w (measureLip p) (E p^2) := by
  have h := call.dm_prices
  have hv : chartWidth (B p) w ≤ w := mul_le_of_le_one_left call.width.le
    (exp_le_one_iff.mpr (by linarith only [call.forecast.large]))
  exact ⟨call.width,call.narrow,h.dim,h.large,(add_le_add
    (div_le_div_of_nonneg_left (zero_le_one.trans h.large) h.hv hv) le_rfl).trans h.price⟩

lemma boundary_product (call : Call p C δ w t I f U)
    {G : Vec I.n → ℝ} (hg : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hl : Lip G (measureLip p)) :
    avg I.sites (fun i => barrier p w U i * G (normalized I i)) ≤
      share p w U * avg I.sites (fun i => G (normalized I i)) + exp (-(E p^6)) := by
  have he := (abs_le.mp (DM.product call.quality (screen_window call) (large_prices call)
    U.ctr hg hl)).2
  rw [← pow_mul,show (2:ℕ)*3 = 6 by decide] at he
  apply (sub_le_iff_le_add'.mp he).trans
  exact add_le_add (mul_le_mul_of_nonneg_right
    (avg.mono fun i _ => (barrier_cap call i).2)
    (avg.nonneg fun _ _ => (hg _).1)) le_rfl

end DN
end FourTerm
