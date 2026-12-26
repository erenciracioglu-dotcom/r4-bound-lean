module

public import FourTermBound.DVDGCyclic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

variable {ξ ζ : Padded I}

def character (I : Box) (ξ x : Padded I) := ∏ i, e (ξ i*x i)

lemma one_coordinate (ξ : Padded I) (i : Fin I.n) :
    character I ξ (fun j => if i = j then 1 else 0) = e (ξ i) := by
  rw [character,prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj,e_zero]
  simp

def pairing (I : Box) : Pairing (Padded I) where
  χ := character I
  symm ξ x := prod_congr rfl (fun _ _ => congrArg e (mul_comm _ _))
  add ξ x y := by simp only [character,Pi.add_apply,mul_add,e_add,prod_mul_distrib]
  norm ξ x := by simp [character,norm_prod,e]
  separates ξ hξ := by
    by_contra! h
    apply hξ
    funext i
    exact e_one _ ((one_coordinate ξ i).symm.trans (h _))

def frequency (I : Box) (ξ : Padded I) : Vec I.n :=
  fun i => ((ξ i).val:ℝ)/(↑(4*I.H i:ℕ):ℝ)

lemma character_pad (ξ : Padded I) (x : Pt I.n) :
    (pairing I).χ ξ (pad I x) = wave (form 0 (frequency I ξ) x) := by
  change character I ξ _ = _
  rw [character,form,zero_add,wave.sum]
  apply prod_congr rfl
  intro i _
  have he : ξ i * pad I x i =
      (↑(((ξ i).val:ℤ) * x i) : ZMod (4*I.H i)) := by
    rw [pad_apply,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,e_int,Int.cast_mul,Int.cast_natCast,frequency]
  exact congrArg wave (by ring)

lemma freq_inj (I : Box) : Function.Injective (frequency I) := by
  intro ξ ζ h
  funext i
  have hh := congrFun h i
  have ht : (↑(4*I.H i:ℕ):ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (4*I.H i))
  simp only [frequency,div_left_inj₀ ht] at hh
  have he : (ξ i).val = (ζ i).val := Nat.cast_injective (R:=ℝ) hh
  rw [← ZMod.natCast_zmod_val (ξ i),he,ZMod.natCast_zmod_val]

end DG
end FourTerm
