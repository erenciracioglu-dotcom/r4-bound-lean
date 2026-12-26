module

public import FourTermBound.DVLinearAxis
public import FourTermBound.DVFrequencies

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid
variable {d : ℕ}

def mesh (M : Fin d → ℕ) := Fintype.piFinset fun i => rangeInt (M i)
def freq (M : Fin d → ℕ) (m : Pt d) : Vec d := fun i => (m i:ℝ)/M i

lemma mesh_card (M : Fin d → ℕ) : (mesh M).card = ∏ i, M i := by
  simp [mesh,rangeInt,Fintype.card_piFinset,Int.card_Ico]

lemma char_add (u : Pt d) (x y : Vec d) : rowValue u (x+y) = rowValue u x + rowValue u y := by
  simp only [rowValue,Pi.add_apply,mul_add,sum_add_distrib]

lemma row_sub (u v : Pt d) (z : Vec d) : rowValue (u-v) z = rowValue u z - rowValue v z := by
  simp only [rowValue,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

lemma freq_exchange (M : Fin d → ℕ) (m u : Pt d) :
    rowValue u (freq M m) = rowValue m (freq M u) := by
  exact sum_congr rfl fun i _ => by unfold freq; ring

lemma residual_grid {z : ℤ} {M : ℕ} (hp : 0 < M) (hz : z ≠ 0) (ha : |z| < M) :
    1 ≤ M * |residual ((z:ℝ)/M)| := by
  let m := nearest ((z:ℝ)/M)
  have he : z - M*m ≠ 0 := by
    intro hh
    have hd : (M:ℤ) ∣ z := ⟨m,sub_eq_zero.mp hh⟩
    exact ha.not_ge (Int.le_of_dvd (abs_pos.mpr hz) (by rcases abs_choice z with ha|ha <;> simpa [ha] using hd))
  have hp' : 0 < (M:ℝ) := by exact_mod_cast hp
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',residual,mul_sub,mul_div_cancel₀ _ hp'.ne']
  have h : (1:ℝ) ≤ |((z-M*m:ℤ):ℝ)| := by
    exact_mod_cast (show 1 ≤ |z-M*m| from Int.add_one_le_iff.mpr (abs_pos.mpr he))
  push_cast at h
  exact h

theorem orthogonal {M : Fin d → ℕ} (hp : ∀ i, 0 < M i) {u : Pt d}
    (h : ∀ i, |u i| < M i) :
    (∑ m ∈ mesh M, wave (rowValue u (freq M m))) =
      if u = 0 then ((∏ i, M i : ℕ):ℂ) else 0 := by
  split
  next e =>
    subst u
    simp [rowValue,mesh_card]
  next e =>
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h'
      exact e (funext h')
    let I : Box := ⟨d,M,hp⟩
    let f (m : Pt d) := Fourier.character m (freq M u)
    have he : cavg (mesh M) (fun m => f (m+axis i)) = cavg (mesh M) f := by
      have hr (m : Pt d) : f (I.rotate i m) = f (m+axis i) := by
        unfold f Fourier.character
        by_cases htop : m i + 1 = (M i:ℤ)
        · have eq : I.rotate i m = (m+axis i) - (M i:ℤ) • axis i := by
            funext j
            by_cases e : j = i <;> simp [I,Box.rotate,htop,axis,e]
          rw [eq,row_sub,wave.sub]
          have hchar : rowValue ((M i:ℤ) • axis i) (freq M u) = (u i:ℝ) := by
            have hh : (M i:ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
            simp [rowValue,Pi.single_apply,axis,ite_mul,mul_ite,freq]
            field_simp
          rw [hchar,wave.integer,map_one,mul_one]
        · have eq : I.rotate i m = m+axis i := by
            funext j
            by_cases e : j = i <;> simp [I,Box.rotate,htop,axis,e]
          rw [eq]
      rw [cavg,cavg]
      simp_rw [← hr]
      rw [show mesh M = I.sites by rfl,I.rotate_sum]
    have hh := residual_grid (hp i) hi (h i)
    have hn : wave (freq M u i) ≠ 1 := by
      intro hw
      have hl := wave.lower (freq M u i)
      rw [hw,sub_self,norm_zero] at hl
      change 1 ≤ (M i:ℝ) * |residual (freq M u i)| at hh
      nlinarith only [hl,hh,Nat.cast_nonneg (α:=ℝ) (M i)]
    have h₁ (m) : f (m+axis i) = wave (freq M u i) * f m := Fourier.char_shift _ _ _
    simp_rw [h₁,cavg.mul] at he
    have hz := (mul_eq_zero.mp (show (wave (freq M u i)-1) * cavg (mesh M) f = 0 by
      rw [sub_one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)
    have ht : ((mesh M).card:ℂ) ≠ 0 := by
      rw [mesh_card]
      exact_mod_cast (prod_pos fun i _ => hp i).ne'
    rw [cavg,Complex.ofReal_natCast,div_eq_zero_iff] at hz
    simp_rw [freq_exchange M _ u]
    exact hz.resolve_right ht

end DJ
end FourTerm
