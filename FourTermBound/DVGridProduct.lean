module

public import FourTermBound.DVGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Grid

abbrev Vec (d : ℕ) := Fin d → ℝ

def bounds {d : ℕ} (x z : Vec d) (w : ℝ) := ∀ i, close (x i) (z i) w
def points (M d : ℕ) : Finset (Pt d) := Fintype.piFinset (fun _ => rangeInt M)
def point {d : ℕ} (M : ℕ) (a : ℝ) (j : Pt d) : Vec d := fun i => center M a (j i)
def value {n d : ℕ} (A : Fin d → Quad n) (x : Pt n) : Vec d := fun i => (A i).eval x
def move {n d : ℕ} (A : Fin d → Quad n) (z : Vec d) : Fin d → Quad n :=
  fun i => (A i).minus (z i)

variable {n d M k : ℕ} {a : ℝ}

lemma bounds.mono {x z : Vec d} {w v : ℝ} (h : bounds x z w) (hw : w ≤ v) :
    bounds x z v := by
  intro i
  obtain ⟨j,hj⟩ := h i
  exact ⟨j,hj.trans hw⟩

lemma near_move (A : Fin d → Quad n) (z : Vec d) (x : Pt n) (w : ℝ) :
    Near (move A z) x w ↔ bounds (value A x) z w := by
  simp only [Near, move, Quad.minus_eval, bounds, value, close]

lemma choose_shift (I : Box) (A : Fin d → Quad I.n) (M : ℕ) :
    ∃ a : ℝ, a < 1 ∧ ∀ x ∈ I.sites, ∀ i, Int.fract (M * value A x i) < a := by
  obtain ⟨a,_,ha,h⟩ := shift ((I.sites ×ˢ univ).image
    fun b : Pt I.n × Fin d => (M:ℝ)*value A b.1 b.2)
  exact ⟨a,ha,fun x hx i => h _ (mem_image.mpr
    ⟨(x,i),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩)⟩

lemma region (b : Vec d) (a : ℝ) (M k : ℕ) :
    ((points M d).filter fun j => bounds b (point M a j) ((k:ℝ)/M)) =
    Fintype.piFinset fun i => hits M k a (b i) := by
  ext j
  rw [mem_filter]
  simp only [points, hits, mem_filter, Fintype.mem_piFinset, bounds, point, forall_and]

theorem count_product (b : Vec d) (hM : 0 < M) (hm : 2*k ≤ M) (ha : a < 1)
    (hx : ∀ i, Int.fract (M*b i) < a) :
    ((points M d).filter fun j => bounds b (point M a j) ((k:ℝ)/M)).card = (2*k)^d := by
  rw [region,Fintype.card_piFinset]
  calc
    _ = ∏ _i : Fin d, 2*k := prod_congr rfl fun i _ => count hM hm ha (hx i)
    _ = _ := by simp

def mass (k d : ℕ) : ℝ := (2*(k:ℝ))^d

theorem count_real (b : Vec d) (hM : 0 < M) (hm : 2*k ≤ M) (ha : a < 1)
    (hx : ∀ i, Int.fract (M*b i) < a) (v : ℝ) :
    (∑ j ∈ points M d, if bounds b (point M a j) ((k:ℝ)/M) then v else 0) =
      mass k d * v := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,count_product b hM hm ha hx]
  simp only [mass,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]

/-- Averages need only local control in each of the two windows. -/
theorem lower (b : Vec d) (hM : 0 < M) (hm : 2*k ≤ M) (ha : a < 1)
    (hx : ∀ i, Int.fract (M*b i) < a) (F : Vec d → ℝ) (v : ℝ)
    (h : ∀ z, bounds b z ((k:ℝ)/M) → v ≤ F z) :
    mass k d * v ≤
      ∑ j ∈ points M d, if bounds b (point M a j) ((k:ℝ)/M) then F (point M a j) else 0 := by
  rw [← count_real b hM hm ha hx v]
  refine sum_le_sum fun j _ => ?_
  split
  · exact h _ ‹_›
  · exact le_rfl

theorem upper (b : Vec d) (hM : 0 < M) (hm : 2*k ≤ M) (ha : a < 1)
    (hx : ∀ i, Int.fract (M*b i) < a) (F : Vec d → ℝ) (v : ℝ)
    (h : ∀ z, bounds b z ((k:ℝ)/M) → F z ≤ v) :
    (∑ j ∈ points M d, if bounds b (point M a j) ((k:ℝ)/M) then F (point M a j) else 0)
      ≤ mass k d * v := by
  rw [← count_real b hM hm ha hx v]
  refine sum_le_sum fun j _ => ?_
  split
  · exact h _ ‹_›
  · exact le_rfl

lemma ratio (d : ℕ) (hk : 0 < k) :
    mass (k+1) d = mass k d * (1+(k:ℝ)⁻¹)^d := by
  unfold mass
  rw [← mul_pow,Nat.cast_succ]
  congr 1
  have h : (k:ℝ) ≠ 0 := by positivity
  field_simp

lemma ratio_width (M : ℕ) (hk : 0 < k) :
    ((↑(k+1:ℕ):ℝ)/M) = (1+(k:ℝ)⁻¹)*((k:ℝ)/M) := by
  have h : (k:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_succ, ← mul_div_assoc, add_mul, inv_mul_cancel₀ h, one_mul]

end Grid
end FourTerm
