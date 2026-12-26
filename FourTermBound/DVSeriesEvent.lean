module

public import FourTermBound.DVSeriesRead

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
variable {A D : ℝ} {M : ℕ}

variable {B : Block j l} {r : Test j l} {x : Pos j → ℤ}

abbrev Residue (j q : ℕ) := Var j → ZMod q
abbrev Tag (j l q : ℕ) := Residue j q × (Fin l → Residue j q × Residue j q)
def reduce (q : ℕ) (x : Col j) : Residue j q := fun k => x k
def tag (q : ℕ) (u : Batch j l) : Tag j l q :=
  (reduce q u.1,fun i => (reduce q (u.2 i).1,reduce q (u.2 i).2))

def keep (s : Residue j q) (x : Col j) : ℂ := if reduce q x = s then 1 else 0

lemma keep_le (s : Residue j q) (x : Col j) : ‖keep s x‖ ≤ 1 := by
  unfold keep
  split <;> simp

def mask (m : Tag j l q) : Test j l where
  lin := keep m.1
  x i := keep (m.2 i).1
  y i := keep (m.2 i).2
  lin_le := keep_le _
  x_le _ := keep_le _
  y_le _ := keep_le _

theorem mask_weight (m : Tag j l q) (u : Batch j l) :
    (mask m).weight u = if tag q u = m then 1 else 0 := by
  split
  next he =>
    subst m
    simp [Test.weight,mask,keep,tag]
  next he =>
    by_cases hx : reduce q u.1 = m.1
    · have ht : ∃ i, (reduce q (u.2 i).1,reduce q (u.2 i).2) ≠ m.2 i := by
        by_contra! hn
        exact he (Prod.ext hx (funext hn))
      obtain ⟨i,hi⟩ := ht
      unfold Test.weight
      rw [prod_eq_zero (mem_univ i) _,mul_zero]
      simp only [mask,keep]
      split
      next ht =>
        rw [ite_eq_right (fun hy => hi (Prod.ext ht hy)),mul_zero]
      simp
    simp [Test.weight,mask,keep,hx]

def unrestricted (j l : ℕ) : Test j l :=
  ⟨fun _ => 1,fun _ _ => 1,fun _ _ => 1,by simp,by simp,by simp⟩

lemma atom_eq (m : Tag j l q) (B : Block j l) (z : Pos j → ℤ) :
    atom B.all (mask m).weight poly z =
      (Cubes.freq B.all (fun u => poly u = z ∧ tag q u = m):ℂ) := by
  rw [atom,Cubes.freq,← cavg.cast]
  apply cavg.congr
  intro u _
  rw [mask_weight]
  split_ifs <;> simp_all

lemma atom_all (B : Block j l) (z : Pos j → ℤ) :
    atom B.all (unrestricted j l).weight poly z =
      (Cubes.freq B.all (fun u => poly u = z):ℂ) := by
  rw [atom,Cubes.freq,← cavg.cast]
  apply cavg.congr
  intro u _
  simp [Test.weight,unrestricted,apply_ite Complex.ofReal]

end Series
end Cubes
end FourTerm
