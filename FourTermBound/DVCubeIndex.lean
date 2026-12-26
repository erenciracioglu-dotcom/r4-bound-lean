module

public import FourTermBound.DVCubeLattice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
open DM DM.Cube
variable {α κ : Type} [Fintype α] {n j q : ℕ} {X : Data n j}

def differences (X : Data n j) : Pt n →+ Pt j where
  toFun f i := coord (X (some i)) f
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def index (X : Data n j) := (differences X).range.index

lemma diff_unit (X : Data n j) (i : Fin j) :
    ∃ a : Pt n, ∀ l, coord (X (some l)) a = if i=l then (index X:ℤ) else 0 := by
  obtain ⟨a,ha⟩ := AddMonoidHom.mem_range.mp ((differences X).range.nsmul_index_mem (unitAt i))
  refine ⟨a,?_⟩
  intro l
  change differences X a l = _
  rw [ha,Pi.smul_apply,nsmul_eq_mul,unitAt]
  simp [index,eq_comm (a:=l)]

lemma diff_covers (p : Fin j → Fin n) :
    Covers (differences X).range (pivot X p).det.natAbs := by
  intro y
  have h : (pivot X p).det • y ∈ (differences X).range := by
    apply AddMonoidHom.mem_range.mpr
    refine ⟨∑ i, y i • rawDual X p i,?_⟩
    funext l
    change coord (X (some l)) _ = _
    simp only [map_sum,map_zsmul,coord_raw,Pi.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_comm]
  rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
  rcases le_total 0 (pivot X p).det with he|he
  · rwa [abs_of_nonneg he]
  rw [abs_of_nonpos he,neg_smul]
  exact AddSubgroup.neg_mem _ h

lemma index_pos (h : Full X) : 0 < index X := by
  obtain ⟨p,hp⟩ := exists_pivot (u:=X) h
  exact (diff_covers p).finite (Int.natAbs_pos.mpr hp)

abbrev Duals (X : Data n j) (q : ℕ) :=
  ∃ η, Dual (hom X) η (q:ℤ)

def extend (a : Pt n) (c : ℤ) : Option (Fin n) → ℤ
  | none => c
  | some i => a i

lemma extend_eval (X : Data n j) (i) (a : Pt n) (c : ℤ) :
    coord (hom X i) (extend a c) = (if i = none then c else 0) + coord (X i) a := by
  change dotInt (extend a c) (hom X i) = _ + dotInt a (X i)
  rw [dotInt,Fintype.sum_option]
  simp [hom,extend,dotInt,mul_ite]

lemma index_duals (h : Full X) : Duals X (index X) := by
  choose a ha using diff_unit X
  let η : Option (Fin j) → Option (Fin n) → ℤ
    | none => extend 0 (index X)
    | some i => extend (a i) (-coord (X none) (a i))
  refine ⟨η,by exact_mod_cast (index_pos h).ne',?_⟩
  intro i l
  cases i <;> cases l <;> simp [η,extend_eval,ha]

end Cubes
end FourTerm
