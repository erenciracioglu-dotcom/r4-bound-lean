module

public import FourTermBound.DVDABoxExtract
public import FourTermBound.DVProgRotate
public import FourTermBound.DVDGCharacters

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

open scoped ComplexConjugate
open Skew
variable {W : Padded I → ℝ} {h ξ : Padded I} {a₁ a₂ : Pt d → ℂ}
  {R : Matrix (Fin d) (Fin I.n) ℤ}

def row (V : Matrix (Fin d) (Fin n) ℤ) : Pt d →+ Pt n where
  toFun v := vecMul v V
  map_zero' := zero_vecMul _
  map_add' _ _ := add_vecMul _ _ _

def direction (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) : Pt d →+ Padded I :=
  (pad I).comp (row V)

def restricted (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (h : Padded I) (W : Padded I → ℝ) (v : Pt d) : ℂ :=
  if v ∈ box M 2 then W (h + direction I V v) else 0

lemma restricted_cap (hw : ∀ x, |W x| ≤ 1) (x) : ‖restricted I V M h W x‖ ≤ 1 := by
  unfold restricted
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw _
  simp

lemma restricted_mem (hx : restricted I V M h W v ≠ 0) : v ∈ box M 2 :=
  by_contra fun hv => hx (ite_eq_right hv)

def twice (M : Fin d → ℕ) (i) := 2*M i

lemma twice_one (M : Fin d → ℕ) : box (twice M) 1 = box M 2 := by
  ext v
  simp only [mem,twice,Nat.cast_mul,Nat.cast_ofNat,one_mul]

lemma twice_eight (M : Fin d → ℕ) : box (twice M) 8 = box M 16 := by
  ext v
  simp only [mem,twice,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (8:ℝ)*2 = 16 by norm_num]

lemma center (h : Padded I) : ∃ c, pad I c = h := by
  refine ⟨fun i => (h i).val,?_⟩
  funext i
  rw [pad_apply,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma direction_wave (V : Matrix (Fin d) (Fin I.n) ℤ) (ξ : Padded I) (x : Pt d) :
    (pairing I).χ ξ (direction I V x) =
      wave ((linearForm (frequency I ξ)).comp (row V) x) := by
  rw [direction,AddMonoidHom.comp_apply,character_pad,FourTerm.form,zero_add]
  rfl

lemma readout (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (h ξ : Padded I) (W : Padded I → ℝ) (m : Bilin (Pt d)) :
    ∃ c Q, Skew.coeff (pairing I) (direction I V) (box M 2)
      (raised m (restricted I V M h W)) ξ = total I V (twice M) c Q W := by
  obtain ⟨c,rfl⟩ := center h
  obtain ⟨Q,hq⟩ := (ordinary m).add
    (Affine.hom ((linearForm (frequency I ξ)).comp (row V))).neg.quadratic
  refine ⟨c,Q,?_⟩
  rw [total,twice_one,Skew.coeff]
  apply sum_congr rfl
  intro x hx
  rw [raised,restricted,ite_eq_left hx,direction_wave,← wave.neg,mul_assoc,← wave.add,hq]
  rfl

end DG.Progression
end FourTerm
