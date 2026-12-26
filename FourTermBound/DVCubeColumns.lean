module

public import FourTermBound.DVColumnSeries
public import FourTermBound.DVLinearAxis

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}

def atFace (x : Col j) (s : Face j) : ℤ := x none + ∑ i ∈ s, x (some i)

def hull (s : Finset ℤ) := s ∪ (s ×ˢ s).image (fun p => p.1-p.2)

def choices (j : ℕ) (s : Finset ℤ) :=
  (Fintype.piFinset (fun _ : Var j => hull s)).filter (fun x => ∀ e, atFace x e ∈ s)

lemma mem_choices {u : Col j} {s : Finset ℤ} :
    u ∈ choices j s ↔ ∀ e, atFace u e ∈ s := by
  rw [choices,mem_filter,and_iff_right_iff_imp]
  intro h
  have h₀ : u none ∈ s := by simpa [atFace] using h ∅
  apply Fintype.mem_piFinset.mpr
  rintro (_|i)
  · exact mem_union_left _ h₀
  apply mem_union_right
  have h₁ : u none + u (some i) ∈ s := by simpa [atFace] using h {i}
  exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨h₁,h₀⟩,add_sub_cancel_left _ _⟩

lemma face_eq (X : Table n j) (s : Face j) (k : Fin n) :
    point (rows X) s k = atFace (X k) s := by
  simp only [point,Cube.vertex,Pi.add_apply,Finset.sum_apply,atFace,rows]

def cubes (j : ℕ) (V : Progressions n) :=
  Fintype.piFinset fun k => choices j (V.axis k)

lemma mem_cubes {V : Progressions n} {X : Table n j} :
    X ∈ cubes j V ↔ In (rows X) V.support := by
  simp only [cubes,Fintype.mem_piFinset,mem_choices,In,Progressions.mem_support,face_eq]
  exact forall_comm

lemma choices_pool {s : Finset ℤ} (h : s ⊆ Ico (0:ℤ) (L:ℤ)) (j : ℕ) :
    choices j s ⊆ pool j L := by
  intro u hu
  have he (e) := mem_Ico.mp (h (mem_choices.mp hu e))
  have hx := he ∅
  simp [atFace] at hx
  apply Fintype.mem_piFinset.mpr
  rintro (_|i)
  · apply mem_Icc.mpr
    omega
  have hy := he {i}
  simp [atFace] at hy
  apply mem_Icc.mpr
  omega

def stretch (a : ℤ) (q : ℕ) (x : Col j) : Col j
  | none => a+q*x none
  | some i => q*x (some i)

lemma stretch_read (a : ℤ) (q : ℕ) (x : Col j) (s : Face j) :
    atFace (stretch a q x) s = a + q * atFace x s := by
  simp only [atFace,stretch,mul_add,mul_sum,add_assoc]

lemma stretch_inj (a : ℤ) (hq : 0 < q) :
    Function.Injective (stretch (j:=j) a q) := by
  intro x y h
  have hn : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  funext i
  cases i with
  | none => exact mul_left_cancel₀ hn (add_left_cancel (congrFun h none))
  | some i => exact mul_left_cancel₀ hn (congrFun h (some i))

end Count
end Cubes
end FourTerm
