module

public import FourTermBound.DVParityClass
public import FourTermBound.DVIndependent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Dyadic
variable {D : ℕ} {S T B : Finset (Pt D)} {q : Pt D → ℕ}

/-- Every selected direction has a positive multiple realized as a difference.
Their product, up to a factor two per direction, bounds the original cardinality. -/
structure Extraction (S B : Finset (Pt D)) (q : Pt D → ℕ) : Prop where
  free : Free B
  pos : ∀ v ∈ B, 0 < q v
  diff : ∀ v ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∀ i, x i - y i = (q v:ℤ) * v i
  count : S.card ≤ ∏ v ∈ B, 2*q v

theorem trivial_extract (h : S.card ≤ 1) : Extraction S ∅ (fun _ => 1) := by
  constructor
  · intro f _ v hv
    exact (notMem_empty v hv).elim
  · simp
  · simp
  · simpa only [prod_empty] using h

lemma doubled {B C : Finset (Pt D)} (hb : B ⊆ C) (q : Pt D → ℕ) :
    (∏ v ∈ C, 2 * (if v ∈ B then 2*q v else 1)) = 2^C.card * ∏ v ∈ B, 2*q v := by
  let f := fun v => if v ∈ B then 2*q v else 1
  have e : (∏ v ∈ B, f v) = ∏ v ∈ C, f v :=
    prod_subset hb fun v _ hv => ite_eq_right hv
  change (∏ v ∈ C, 2 * f v) = _
  rw [prod_mul_distrib,prod_const,← e]
  congr 1
  exact prod_congr rfl fun _ hv => ite_eq_left hv

lemma Shrink.expand (h : Shrink S T) {a : Pt D} (ha : a ∈ S) (e : Extraction T B q) :
    ∃ C r, Extraction S C r := by
  obtain ⟨C,hb,hc,hf,hs⟩ := extend e.free (diffs S a)
  let r := fun v => if v ∈ B then 2*q v else 1
  refine ⟨C,r,hf,?_,?_,?_⟩
  · intro v _
    unfold r
    split
    · exact Nat.mul_pos (by decide) (e.pos _ ‹_›)
    · exact Nat.zero_lt_one
  · intro v hv
    by_cases he : v ∈ B
    · obtain ⟨x,hx,y,hy,hxy⟩ := e.diff v he
      obtain ⟨z,hz,w,hw,he'⟩ := h.lift x hx y hy
      refine ⟨z,hz,w,hw,fun i => ?_⟩
      simp only [he',hxy,r,ite_eq_left he,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    · have hd := (mem_union.mp (hc hv)).resolve_left he
      obtain ⟨x,hx,hv'⟩ := mem_image.mp hd
      refine ⟨x,hx,a,ha,fun i => ?_⟩
      simp only [r,ite_eq_right he,Nat.cast_one,one_mul]
      exact congrFun hv' i
  · unfold r
    rw [doubled hb]
    exact h.count.trans (Nat.mul_le_mul (count_via hs) e.count)

lemma confined.extract {N : ℕ} (h : confined S N) : ∃ B q, Extraction S B q := by
  induction N generalizing S with
  | zero =>
    refine ⟨_,_,trivial_extract (card_le_one.mpr ?_)⟩
    intro x hx y hy
    funext i
    have hh := abs_le.mp (h x hx y hy i)
    omega
  | succ N ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · exact ⟨_,_,trivial_extract (by simp [he])⟩
    obtain ⟨a,ha⟩ := hs
    obtain ⟨T,hT⟩ := shrink ⟨a,ha⟩
    obtain ⟨B,q,hb⟩ := ih (hT.reduce h)
    exact hT.expand ha hb

theorem extract (S : Finset (Pt D)) : ∃ B q, Extraction S B q := by
  obtain ⟨N,h⟩ := bound_exists S
  exact h.extract

end Dyadic
end FourTerm
