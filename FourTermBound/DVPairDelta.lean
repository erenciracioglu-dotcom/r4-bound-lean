module

public import FourTermBound.DVPairPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}

def summand (ν : Pos j → ℝ) : (Pos j → ℤ) →+ ℝ where
  toFun v := ∑ i, ν i * v i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

lemma phase_left (ν : Pos j → ℝ) (x u y : Col j) (k : ℤ) :
    phase ν (x + k • u) y = phase ν x y + k * phase ν u y := by
  change summand ν (productLeft y (x + k • u)) = _
  rw [map_add,map_zsmul,map_add,map_zsmul,zsmul_eq_mul]
  rfl

lemma phase_right (ν : Pos j → ℝ) (x y v : Col j) (k : ℤ) :
    phase ν x (y + k • v) = phase ν x y + k * phase ν x v := by
  change summand ν (productRight x (y + k • v)) = _
  rw [map_add,map_zsmul,map_add,map_zsmul,zsmul_eq_mul]
  rfl

def line (L : ℕ) (x : Col j) (i : Var j) (y : ℕ) :=
  Function.update x i ((y:ℤ)-L)

lemma line_eq (L : ℕ) (x : Col j) (i : Var j) (y : ℕ) :
    line L x i y = line L x i 0 + (y:ℤ) • unitAt i := by
  rw [line,line,change_entry x i _ ((↑(0:ℕ):ℤ)-L)]
  simp

lemma delta (ν : Pos j → ℝ) (i : Pos j) (L : ℕ) (x y : Col j) (u v : ℕ) :
    phase ν (line L x (probe i).1 u) (line L y (probe i).2 v) =
      phase ν (line L x (probe i).1 u) (line L y (probe i).2 0) +
      v * phase ν (line L x (probe i).1 0) (unitAt (probe i).2) + (v*ν i)*u := by
  rw [line_eq L y _ v,phase_right,line_eq L x _ u,phase_left ν _ _ (unitAt _),phase_probe]
  push_cast
  ring

lemma avg_band (L : ℕ) (f : ℤ → ℂ) :
    cavg (band L) f = cavg (range (2*L+1)) (fun x => f ((x:ℤ)-L)) := by
  rw [cavg,cavg,band_size,card_range]
  congr 1
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ℤ)-L)
  · intro i hi
    replace hi := mem_range.mp hi
    apply mem_Icc.mpr
    omega
  · intro i _ k _ h
    omega
  · intro i hi
    replace hi := mem_Icc.mp hi
    exact ⟨(i+L).toNat,mem_range.mpr (by omega),by omega⟩
  intros
  rfl

end Series
end Cubes
end FourTerm
