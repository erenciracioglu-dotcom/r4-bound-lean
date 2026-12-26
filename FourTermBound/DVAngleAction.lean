module

public import FourTermBound.DVAngleModes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

open Fejer Fourier


variable {W : β → Test 0 k} {θ : β → Vec k}

def entry (a : β → ℝ) (W : β → Test 0 k) (θ : β → Vec k) (i : β) (x : Vec k) :=
  a i * (W i).F 0 (θ i+x)

def spectrum (b : ℝ) (a : β → ℝ) (W : β → Test 0 k) (θ : β → Vec k) (u : Pt k) (i : β) :=
  (a i:ℂ) * (mode b (W i) u * wave (rowValue u (θ i)))

def important (b : ℝ) (s : Finset β) (a : β → ℝ) (W : β → Test 0 k) (θ : β → Vec k) :=
  visible s (band b k) (spectrum b a W θ) (tiny b k)

def residualSpace (b : ℝ) (s : Finset β) (a : β → ℝ) (W : β → Test 0 k) (θ : β → Vec k) :=
  nullspace (important b s a W θ)

lemma entry_cap (ha : ∀ i ∈ s, |a i| ≤ 1) (W : β → Test 0 k) (θ : β → Vec k)
    (i : β) (hi : i ∈ s) (x : Vec k) : |entry a W θ i x| ≤ 1 := by
  obtain ⟨hl,hu⟩ := (W i).cap 0 (θ i+x)
  rw [entry,abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_left hl (ha i hi)).trans hu

lemma angle_grid (hb : 100 ≤ b) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hw : ∀ i ∈ s, Data (W i) b) (θ : β → Vec k) (H : AddSubgroup (Vec k)) :
    represents s (band b k) (fun i (x : H) => entry a W θ i x)
      (spectrum b a W θ) (fun j x => wave (rowValue j (x:Vec k))) (exp (-b)) := by
  intro i hi x
  have he := mode_approx hb (hw i hi) (θ i+x)
  have h : ‖(a i:ℂ) * (((W i).F 0 (θ i+x):ℂ) -
      ∑ u ∈ band b k, mode b (W i) u * wave (rowValue u (θ i+x)))‖ ≤ exp (-b) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans he
  simpa only [entry,Complex.ofReal_mul,spectrum,mul_sub,mul_sum,char_add,wave.add,mul_assoc] using h

theorem angle (hb : 100 ≤ b) (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hw : ∀ i ∈ s, Data (W i) b)
    (hr : exp (-(b/2)) ≤ r) (hu : η+r/100 ≤ avg s fun i => a i * (W i).F 0 (θ i))
    (w : β → Vec k) (h : ∀ i ∈ s, w i ∈ residualSpace b s a W θ) :
    ∃ x ∈ residualSpace b s a W θ,
      η < avg s fun i => a i * (W i).F 0 (θ i + (x+w i)) := by
  let H := residualSpace b s a W θ
  let v : β → H := fun i => if hi : i ∈ s then ⟨w i,h i hi⟩ else 0
  have he (i) (hi : i ∈ s) : (v i:Vec k) = w i := by simp [v,hi]
  have hd : η < (avg s fun i => entry a W θ i ((0:H):Vec k)) -
      (2*exp (-b)+(band b k).card*(2*tiny b k)) := by
    simp only [entry,AddSubgroup.coe_zero,add_zero]
    linarith only [hu,remainder hb k hr]
  obtain ⟨x,hx⟩ := change hs (angle_grid hb ha hw θ H) (show 0 ≤ tiny b k from (exp_pos _).le)
    (fun j => by simp [rowValue])
    (fun _ _ => (wave.norm _).le)
    (fun j hj x => by rw [show rowValue j (x:Vec k) = 0 from x.property j hj,wave.zero])
    (fun i hi x => entry_cap ha W θ i hi x) hd v
  refine ⟨x,x.property,hx.trans_eq (avg.congr ?_)⟩
  intro i hi
  change a i * (W i).F 0 (θ i + ((x:Vec k) + (v i:Vec k))) = _
  rw [he i hi]

end Signal
end FourTerm
