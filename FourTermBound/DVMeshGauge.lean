module

public import FourTermBound.DVMeshControl

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

def values (L x : Vec n) := insert (0:ℝ) (univ.image fun i => |x i| / L i)
lemma origin (L x : Vec n) : 0 ∈ values L x := mem_insert_self _ _
def gauge (L x : Vec n) := (values L x).max' ⟨0,origin _ _⟩

lemma nonneg (L x : Vec n) : 0 ≤ gauge L x := le_max' _ _ (origin L x)

lemma gauge_le (hL : ∀ i, 0 < L i) (hs : 0 ≤ s) :
    gauge L x ≤ s ↔ Scale L x s := by
  constructor
  · intro h i
    apply (div_le_iff₀ (hL i)).mp
    exact (le_max' (values L x) _ (mem_insert_of_mem (mem_image_of_mem
      (fun i => |x i|/L i) (mem_univ i)))).trans h
  intro h
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | hi
  · exact hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact (div_le_iff₀ (hL i)).mpr (h i)

lemma in_gauge (hL : ∀ i, 0 < L i) (x : Vec n) :
    Scale L x (gauge L x) := (gauge_le hL (nonneg _ _)).mp le_rfl

lemma Scale.sub (hx : Scale L x s) (hy : Scale L y t) : Scale L (x-y) (s+t) := by
  intro i
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hx i) (hy i))

lemma distance (hL : ∀ i, 0 < L i) (hs : 0 ≤ s) (h : Scale L (x-y) s) :
    |gauge L x-gauge L y| ≤ s := by
  have ha : gauge L x ≤ s+gauge L y := by
    apply (gauge_le hL (add_nonneg hs (nonneg _ _))).mpr
    intro j
    rw [add_mul]
    simpa only [Pi.sub_apply,sub_add_cancel] using
      (abs_add_le ((x-y) j) (y j)).trans (add_le_add (h j) (in_gauge hL y j))
  have hb : gauge L y ≤ gauge L x+s := by
    apply (gauge_le hL (add_nonneg (nonneg _ _) hs)).mpr
    simpa only [sub_sub_cancel] using (in_gauge hL x).sub h
  rw [abs_le]
  constructor <;> linarith only [ha,hb]

end DG.Mesh
end FourTerm
