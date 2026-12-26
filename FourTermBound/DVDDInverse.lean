module

public import FourTermBound.DVDDVolume

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

open Matrix
namespace Volume
variable {W : Fin (m+d) → Twin m d} {v : Twin m d} {i j : Fin (m+d)}
  {ω : Vec (m+d)}

def synth (W : Fin (m+d) → Twin m d) : Vec (m+d) →ₗ[ℝ] Twin m d where
  toFun x := ∑ i, x i • W i
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]

lemma synth_at (W : Fin (m+d) → Twin m d) (x : Vec (m+d)) :
    synth W x = ∑ i, x i • W i := rfl

lemma read_synth (h : vol W ≠ 0) (x : Vec (m+d)) : coordinates W (synth W x) = x := by
  ext i
  rw [coordinates_at]
  have hh : pack (synth W x) = ∑ j, x j • rows W j := by
    rw [synth_at,map_sum]
    simp only [map_smul,row_at]
  change ((rows W).updateRow i (pack (synth W x))).det / vol W = x i
  rw [hh,det_updateRow_sum,smul_eq_mul]
  exact mul_div_cancel_right₀ (x i) h

lemma synth_read (h : vol W ≠ 0) (v : Twin m d) :
    synth W (coordinates W v) = v := by
  have hi : Function.Injective (pack.comp (synth W)) := by
    intro x y he
    have hh := congrArg (coordinates W) (injective (show pack (synth W x) =
      pack (synth W y) from he))
    rwa [read_synth h,read_synth h] at hh
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi (pack v)
  have he := injective (show pack (synth W x) = pack v from hx)
  rw [← he,read_synth h]

lemma coordinates_diag (h : vol W ≠ 0) (i) : coordinates W (W i) i = 1 := by
  rw [coordinates_at,co_self,div_self h]

lemma coordinates_off (W : Fin (m+d) → Twin m d) (h : j ≠ i) :
    coordinates W (W j) i = 0 := by rw [coordinates_at,co_other h,zero_div]

def Whole (W : Fin (m+d) → Twin m d) := ∀ i, ∃ t p, W i = lattice t p

lemma Whole.vol_int (h : Whole W) : ∃ z : ℤ, vol W = z := by
  choose T Y he using h
  let M : Matrix (Fin (m+d)) (Fin (m+d)) ℤ := Matrix.of fun i => Fin.append (T i) (Y i)
  have hh : rows W = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    rw [row_at,he]
    change pack _ j = ((Fin.append (T i) (Y i) j:ℤ):ℝ)
    cases j using Fin.addCases with
    | left j => rw [left,Fin.append_left]; rfl
    | right j => rw [right,Fin.append_right]; rfl
  exact ⟨M.det,by rw [vol,hh,← RingHom.map_det]; rfl⟩

lemma Whole.update (h : Whole W) (i) (x : Pt m) (y : Pt d) :
    Whole (Function.update W i (lattice x y)) := by
  intro j
  rw [Function.update_apply]
  split
  · exact ⟨x,y,rfl⟩
  exact h _

lemma Whole.large (h : Whole W) (hv : vol W ≠ 0) : 1 ≤ |vol W| := by
  obtain ⟨z,hz⟩ := h.vol_int
  rw [hz] at hv ⊢
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hv : z ≠ 0)

end Volume

end DD
end FourTerm
