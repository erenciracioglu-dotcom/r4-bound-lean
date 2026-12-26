module

public import FourTermBound.DVDFBoundsNear
public import FourTermBound.DVDFTranslate
public import Mathlib.Logic.Equiv.Fin.Basic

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

lemma near_box {y : Pt I.n} (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i) :
    Tensor.Near (uniform I.sites) y (4*ε*I.n) := by
  intro f M hf
  have hm := (abs_nonneg _).trans (hf 0)
  have hh (x : Pt I.n) := abs_le.mp (hf x)
  have ha := Translate.box_shift (I:=I) (E:=f) (F:=fun x => f (x+y)) he he' hy hm
    (fun x _ => (hh x).2) (fun x _ => neg_le.mp (hh (x+y)).1) (fun _ _ => rfl)
  have hd := Translate.box_shift (I:=I) (E:=fun x => f (x+y)) (F:=f)
    (y:=-y) he he' (fun i => by simpa using hy i) hm
    (fun x _ => (hh _).2) (fun x _ => neg_le.mp (hh _).1) (fun x _ => by simp)
  rw [unif,unif,abs_le]
  constructor <;> linarith only [ha,hd]

abbrev shape (m : ℕ) (U : Fin n → ℕ) : Box where
  n := n*m
  H k := 2*U (finProdFinEquiv.symm k).1+1
  pos _ := Nat.succ_pos _

def shiftIn (m : ℕ) (U : Fin n → ℕ) (x : Pt (n*m)) : Slopes n m :=
  fun i j => x (finProdFinEquiv (i,j)) - U i

def readShift (Y : Slopes n m) (k : Fin (n*m)) : ℤ :=
  Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

lemma coord (U : Fin n → ℕ) (i : Fin n) (j : Fin m) :
    (shape m U).H (finProdFinEquiv (i,j)) = 2*U i+1 := by simp

lemma shift_inj (m : ℕ) (U : Fin n → ℕ) : Function.Injective (shiftIn m U) := by
  intro x y h
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  have hh := congrFun (congrFun h i) j
  simp only [shiftIn] at hh
  omega

lemma shift_map (m : ℕ) (U : Fin n → ℕ) :
    (shape m U).sites.image (shiftIn m U) = choices m U := by
  ext A
  rw [mem_image,directions]
  constructor
  · rintro ⟨x,hx,rfl⟩ i j
    have hh := ((shape m U).mem x).mp hx (finProdFinEquiv (i,j))
    rw [coord] at hh
    rw [shiftIn,band,mem_Icc]
    omega
  intro ha
  let x : Pt (n*m) := readShift (fun i j => A i j+U i)
  refine ⟨x,((shape m U).mem _).mpr ?_,?_⟩
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    have hh := mem_Icc.mp (ha i j)
    simp only [x,readShift,Equiv.symm_apply_apply]
    omega
  ext i j
  simp [shiftIn,x,readShift]


end DF.Residues
end FourTerm
