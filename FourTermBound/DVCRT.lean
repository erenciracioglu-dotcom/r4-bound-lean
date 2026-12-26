module

public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j n q r : ℕ}

lemma join_match (h : q.Coprime r) {x y : Pt n} (hx : Matches q x y) (hy : Matches r x y) :
    Matches (q*r) x y :=
  fun i => Int.natCast_dvd.mpr
    (h.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hx i)) (Int.natCast_dvd.mp (hy i)))

/-- A simultaneous integer lift at two coprime moduli. -/
def glue (q r : ℕ) (x y : Pt n) : Pt n := fun i =>
  (r:ℤ)*(q:ℤ).gcdB r*x i + (q:ℤ)*(q:ℤ).gcdA r*y i

lemma bezout (h : q.Coprime r) :
    (q:ℤ)*(q:ℤ).gcdA r + (r:ℤ)*(q:ℤ).gcdB r = 1 := by
  rw [← Int.gcd_eq_gcd_ab,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast,h.gcd_eq_one,
    Nat.cast_one]

lemma glue_left (h : q.Coprime r) (x y : Pt n) : Matches q (glue q r x y) x := by
  intro i
  refine ⟨(q:ℤ).gcdA r*(y i-x i),?_⟩
  unfold glue
  linear_combination x i * bezout h

lemma glue_right (h : q.Coprime r) (x y : Pt n) : Matches r (glue q r x y) y := by
  intro i
  refine ⟨(q:ℤ).gcdB r*(x i-y i),?_⟩
  unfold glue
  linear_combination y i * bezout h

lemma glue_linear {B A : Fin j → Pt n} {x y : Pt n} (hm : Matches q x y)
    (ha : ∀ i, Matches q (B i) (A i)) : Matches q (linear B x) (linear A y) :=
  fun i => mod_sum fun l => mod_mul (ha i l) (hm l)

theorem glue_avg (n : ℕ) (h : q.Coprime r) (hq : 0 < q) (hr : 0 < r)
    {f : Pt n → ℝ} (hf : Cyclic (q*r) f) :
    avg (cube n (q*r)) f =
      avg (cube n q) (fun x => avg (cube n r) (fun y => f (glue q r x y))) := by
  let P := cube n q ×ˢ cube n r
  let φ (z : Pt n × Pt n) := rems (q*r) (glue q r z.1 z.2)
  have hin : Set.InjOn φ P := by
    intro x hx y hy he
    have he' := (matches_iff (q*r) (glue q r x.1 x.2) (glue q r y.1 y.2)).mpr he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨h₃,h₄⟩ := mem_product.mp hy
    refine Prod.ext (cube_unique h₁ h₃ ?_) (cube_unique h₂ h₄ ?_)
    · exact (glue_left h _ _).symm.trans ((he'.mod (dvd_mul_right q r)).trans (glue_left h _ _))
    · exact (glue_right h _ _).symm.trans ((he'.mod (dvd_mul_left r q)).trans (glue_right h _ _))
  have ep : P.image φ = cube n (q*r) := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => rems_mem (Nat.mul_pos hq hr) _)
    rw [card_image_of_injOn hin,card_product,cube_card,cube_card,cube_card,mul_pow]
  rw [← ep,avg,card_image_of_injOn hin,sum_image hin]
  have he (z) : f (φ z) = f (glue q r z.1 z.2) := hf _ _ (match_rems _ _)
  simp only [P,he,avg,card_product,Nat.cast_mul,sum_product,div_eq_mul_inv,← sum_mul,mul_inv]
  ring

end DQ
end FourTerm
