module

public import FourTermBound.DVMeanLimit
public import FourTermBound.DVModes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Integral
open Grid
variable {α β : Type}

variable {s : Finset β} {f : β → α → ℂ}

lemma finite.sum (h : ∀ i ∈ s, finite (f i)) :
    finite (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact finite.const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma sum [AddCommGroup α] (h : ∀ i ∈ s, finite (f i)) :
    take (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, take (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,const]
  | @insert i s hi ih =>
    have hh := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [add (h i (mem_insert_self _ _)) (finite.sum hh),ih hh]

lemma finite.wave (f : α → ℝ) : finite (fun x => FourTerm.wave (f x)) :=
  ⟨1,fun _ => (FourTerm.wave.norm _).le⟩

lemma mul_right [AddCommGroup α] (z : ℂ) {f : α → ℂ} (hf : finite f) :
    take (fun x => f x * z) = take f * z := by
  simpa only [mul_comm z] using mul z hf

open DJ Fourier
variable {k : ℕ}

lemma vanish (u : Pt k) (h : u ≠ 0) : take (character u) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  let s : Vec k := Pi.single i (1/(2*(u i:ℝ)))
  have he : rowValue u s = 1/2 := by
    simp [s,rowValue,Pi.single_apply,mul_ite]
    have hp : (u i:ℝ) ≠ 0 := by exact_mod_cast hi
    field_simp
  have hw : wave (1/2) ≠ 1 := by
    intro hc
    have hs := wave.lower (1/2)
    norm_num [hc,residual,nearest] at hs
  have hf : finite (character u) := finite.wave _
  have ht := translate hf s
  simp only [character,char_add,he,wave.add] at ht
  change take (fun x => character u x * wave (1/2)) = _ at ht
  rw [mul_right _ hf] at ht
  exact (mul_eq_zero.mp (show take (character u) * (wave (1/2)-1) = 0 by
    rw [mul_sub,mul_one]; exact sub_eq_zero.mpr ht)).resolve_right (sub_ne_zero.mpr hw)

lemma character_integral (u v : Pt k) :
    take (character (u-v)) = if u = v then 1 else 0 := by
  split
  next e =>
    subst v
    rw [sub_self,show character (0:Pt k) = fun _ => 1 by ext; simp [character,rowValue],const]
  next e => exact vanish _ (sub_ne_zero.mpr e)

end Integral
end FourTerm
