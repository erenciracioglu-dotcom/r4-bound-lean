module

public import FourTermBound.DVDRRect
public import FourTermBound.DVTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory Filter CX
namespace Box
variable (I : Box)

def bin (x : Vec I.n) (i : Fin I.n) : ℤ := ⌊(I.H i:ℝ)*x i⌋

lemma bin_mem {x : Vec I.n} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) :
    I.bin x ∈ I.sites := by
  rw [I.mem]
  intro i
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hh.le (hx i).1),Int.floor_lt.mpr ?_⟩
  rw [Int.cast_natCast]
  exact mul_lt_of_lt_one_right hh (hx i).2

lemma bin_preimage (k : Pt I.n) :
    {x | I.bin x = k} = Set.univ.pi fun i =>
      Set.Ico ((k i:ℝ)/I.H i) (((k i:ℝ)+1)/I.H i) := by
  ext x
  simp only [Set.mem_ofPred_eq,funext_iff,Set.mem_univ_pi,Set.mem_Ico,bin,Int.floor_eq_iff]
  apply forall_congr'
  intro i
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  rw [div_le_iff₀ hh,lt_div_iff₀ hh,mul_comm (x i)]

lemma bin_meas (k : Pt I.n) : MeasurableSet {x | I.bin x = k} := by
  rw [bin_preimage]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma bin_mass (k : Pt I.n) (hk : k ∈ I.sites) :
    (cubeLaw I.n).real {x | I.bin x = k} = (I.sites.card:ℝ)⁻¹ := by
  rw [I.bin_preimage,measureReal_def,cube_pi,Measure.pi_pi,ENNReal.toReal_prod,
    I.card,Nat.cast_prod,← prod_inv_distrib]
  apply prod_congr rfl
  intro i _
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  obtain ⟨ha,hb⟩ := (I.mem _).mp hk i
  have ha' : 0 ≤ (k i:ℝ) := by exact_mod_cast ha
  have hb' : (k i:ℝ)+1 ≤ I.H i := by exact_mod_cast (show k i+1 ≤ (I.H i:ℤ) by omega)
  have hs : Set.Ico ((k i:ℝ)/I.H i) (((k i:ℝ)+1)/I.H i) ⊆ Set.Icc 0 1 :=
    fun _ hx => ⟨(div_nonneg ha' hh.le).trans hx.1,
      hx.2.le.trans ((div_le_one hh).mpr hb')⟩
  rw [Measure.restrict_apply measurableSet_Ico,Set.inter_eq_left.mpr hs]
  change MeasureTheory.volume.real (Set.Ico ((k i:ℝ)/I.H i) (((k i:ℝ)+1)/I.H i)) = _
  rw [Real.volume_real_Ico,← sub_div,add_sub_cancel_left,one_div,max_eq_left (by positivity)]

lemma ae_inside (n : ℕ) : ∀ᵐ x ∂cubeLaw n, ∀ i, x i ∈ Set.Ico (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  apply (DR.marginal i).quasiMeasurePreserving.ae
  unfold DR.intervalLaw
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ico

lemma bin_formula (f : Pt I.n → ℝ) :
    Integrable (fun x => f (I.bin x)) (cubeLaw I.n) ∧
    (∫ x, f (I.bin x) ∂cubeLaw I.n) = avg I.sites f := by
  let g (k : Pt I.n) := Set.indicator {x | I.bin x = k} (fun _ => f k)
  have hi (k) (_ : k ∈ I.sites) : Integrable (g k) (cubeLaw I.n) :=
    (integrable_const _).indicator (I.bin_meas k)
  have he : (fun x => f (I.bin x)) =ᵐ[cubeLaw I.n] fun x => ∑ k ∈ I.sites, g k x := by
    filter_upwards [ae_inside I.n] with x hx
    simp [g,Set.indicator_apply,I.bin_mem hx]
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi,avg,div_eq_inv_mul,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [show (∫ x, g k x ∂cubeLaw I.n) = _ from
    integral_indicator_const (μ:=cubeLaw I.n) (f k) (I.bin_meas k),I.bin_mass k hk,smul_eq_mul]

theorem cells {G : Vec I.n → ℝ} {F : Pt I.n → ℝ} {ε : ℝ}
    (hi : Integrable G (cubeLaw I.n))
    (h : ∀ x, (∀ i, x i ∈ Set.Ico (0:ℝ) 1) → |F (I.bin x) - G x| ≤ ε) :
    |avg I.sites F - ∫ x, G x ∂cubeLaw I.n| ≤ ε := by
  obtain ⟨hf,he⟩ := I.bin_formula F
  rw [← he,← integral_sub hf hi,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C:=ε) ?_)
  · simp
  exact (ae_inside _).mono fun x hx => by simpa only [Real.norm_eq_abs] using h x hx

end Box
end FourTerm
