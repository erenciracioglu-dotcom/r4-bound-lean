module

public import FourTermBound.DVDFBoxNear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open DI.Sample Tensor
variable {I : Box} {U : Fin n → ℕ} {ε : ℝ} {Y : Slopes n m}

lemma shift_along (U : Fin n → ℕ) (x : Pt (n*m)) (Y : Slopes n m) :
    shiftIn m U (x+readShift Y) = shiftIn m U x + Y := by
  ext i j
  simp only [shiftIn,readShift,Equiv.symm_apply_apply,Pi.add_apply]
  ring

lemma shift_avg (m : ℕ) (U : Fin n → ℕ) (g : Slopes n m → ℝ) :
    avg (choices m U) g = avg (shape m U).sites (fun x => g (shiftIn m U x)) := by
  rw [← shift_map,avg,avg,card_image_of_injective _ (shift_inj m U),sum_image (shift_inj m U).injOn]

lemma near_slopes (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hy : ∀ i j, |(Y i j:ℝ)| ≤ ε*U i) :
    Tensor.Near (uniform (choices m U)) Y (4*ε*((n:ℝ)*m)) := by
  have ht (k : Fin (n*m)) : |(readShift Y k:ℝ)| ≤ ε*(shape m U).H k := by
    unfold readShift
    apply (hy _ _).trans
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show
      U (finProdFinEquiv.symm k).1 ≤ 2*U (finProdFinEquiv.symm k).1+1 by omega)) he
  have hh := near_box (I:=shape m U) he he' ht
  rw [show ((shape m U).n:ℝ) = (n:ℝ)*m from Nat.cast_mul n m] at hh
  exact near_map hh (shiftIn m U) (fun x => shift_along _ x Y) (shift_avg _ _)

lemma near_path {U : Fin I.n → ℕ} {A : DI.Sample.Path I.n m}
    (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hy : ∀ i j, |(A.1 i j:ℝ)| ≤ ε*U i) (hx : ∀ i, |(A.2 i:ℝ)| ≤ ε*I.H i) :
    Tensor.Near (uniform (choices m U ×ˢ I.sites)) A
      (4*ε*((I.n:ℝ)*m)+4*ε*I.n) :=
  near_pair ⟨0,stopped _ _⟩ ⟨0,I.origin⟩ (near_slopes he he' hy) (near_box he he' hx)


end DF.Residues
end FourTerm
