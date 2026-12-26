module

public import FourTermBound.DVOneRadius

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Local
variable {n d k m : ℕ} {v L : ℝ} {V : Window d k}

def sheet (b : Vec d) (v : ℝ) (m : ℕ) (t : Pt d) : Prop :=
  block b v ∧ ∀ i, ∃ j : ℤ, nearest (b i) = t i + (m:ℤ)*j

def rescale (m : ℕ) (t : Pt d) (b : Vec d) : Vec d :=
  fun i => (b i-t i)/m

lemma adjust {x : ℝ} {t j : ℤ} (hm : 0 < m) :
    |(x-t)/m-j| ≤ v/m ↔ |x-((t:ℝ)+m*j)| ≤ v := by
  have h : 0 < (m:ℝ) := by positivity
  have he : (x-t)/m-j = (x-((t:ℝ)+m*j))/m := by field_simp;ring
  rw [he, abs_div, abs_of_pos h, div_le_div_iff_of_pos_right h]

lemma small_div (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4) : v/(m:ℝ) ≤ 1/4 :=
  (div_le_self hv.le (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans hu

lemma lift_of_block {b : Vec d} {t : Pt d} (hm : 0 < m) (hu : v ≤ 1/4)
    (h : block (rescale m t b) (v/m)) (i : Fin d) :
    nearest (b i) = t i + (m:ℤ)*nearest (rescale m t b i) := by
  have hh := h i
  unfold residual at hh
  have hb := (adjust (x:=b i) (t:=t i) (j:=nearest (rescale m t b i)) (v:=v) hm).mp hh
  apply nearest_eq
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  exact hb.trans_lt (by linarith only [hu])

theorem sheet_iff (b : Vec d) (t : Pt d) (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4) :
    sheet b v m t ↔ block (rescale m t b) (v/m) := by
  constructor
  · rintro ⟨h,g⟩ i
    obtain ⟨j,hj⟩ := g i
    have hi := h i
    rw [residual,hj,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hi
    have he := (adjust (x:=b i) (t:=t i) (j:=j) hm).mpr hi
    have eq : nearest (rescale m t b i) = j :=
      nearest_eq (he.trans_lt (by linarith only [small_div hm hv hu]))
    rw [residual,eq]
    exact he
  · intro h
    refine ⟨fun i => ?_, fun i => ⟨_,lift_of_block hm hu h i⟩⟩
    rw [residual,lift_of_block hm hu h i,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact (adjust hm).mp (h i)

lemma scale_arg {b : Vec d} {t : Pt d} (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4)
    (h : block (rescale m t b) (v/m)) :
    arg b v = arg (rescale m t b) (v/m) := by
  ext i
  rw [arg, arg,residual,residual,lift_of_block hm hu h i,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hm' : 0 < (m:ℝ) := by positivity
  unfold rescale
  field_simp
  ring

def rematrix (V : Window d k) (m : ℕ) : Window d k :=
  ⟨V.W,V.ψ,fun j i => V.D j i*m⟩

lemma rematrix_reg (h : Regular V L) (m : ℕ) : Regular (rematrix V m) L :=
  ⟨h.cap,h.stop,h.smooth,h.test,h.periodic,h.lip⟩

def translate (V : Window d k) (t : Pt d) (z : Vec k) : Vec k :=
  fun j => z j + ∑ i, V.D j i * t i

lemma scale_weight {b : Vec d} {t : Pt d} (hm : 0 < m) (hv : 0 < v) (hu : v ≤ 1/4)
    (h : block (rescale m t b) (v/m)) (V : Window d k) (z : Vec k) :
    liftedWeight V v b z =
    liftedWeight (rematrix V m) (v/m) (rescale m t b) (translate V t z) := by
  have h₁ : lifted V b z = lifted (rematrix V m) (rescale m t b) (translate V t z) := by
    ext j
    simp only [lifted,translate,rematrix, add_assoc,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [lift_of_block hm hu h i,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  rw [liftedWeight,liftedWeight, h₁,scale_arg hm hv hu h]
  rfl

lemma scaled_quad (P : Fin d → Quad n) (t : Pt d) (m : ℕ) :
    ∃ A : Fin d → Quad n, ∀ x, value A x = rescale m t (value P x) := by
  have h : ∀ i, Quadratic fun x => rescale m t (value P x) i := by
    intro i
    simp only [rescale,value,div_eq_mul_inv,mul_comm _ (m:ℝ)⁻¹]
    have a := (quadratic_eval ((P i).minus (t i))).mul_left (m:ℝ)⁻¹
    simpa only [Quad.minus_eval] using a
  exact ⟨fun i => (h i).choose,fun x => funext fun i => (h i).choose_spec x⟩

lemma translated_quad (Z : Fin k → Quad n) (V : Window d k) (t : Pt d) :
    ∃ Z' : Fin k → Quad n, ∀ x, value Z' x = translate V t (value Z x) := by
  have h : ∀ j, Quadratic fun x => translate V t (value Z x) j :=
    fun j => (quadratic_eval (Z j)).add (Quadratic.const _)
  exact ⟨fun j => (h j).choose,fun x => funext fun j => (h j).choose_spec x⟩

end Local
end FourTerm
