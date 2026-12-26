module

public import FourTermBound.DVBox
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


/- Dyadic lattice extraction for DK §2. The intermediate rank is over the two-element
field. The only lattice vectors used later come from rescaled differences. -/
namespace Dyadic
variable {D : ℕ}

abbrev Bits (D : ℕ) := Fin D → ZMod 2
def parity (x : Pt D) : Bits D := fun j => x j

def combination (B : Finset (Pt D)) (f : Pt D → ZMod 2) : Bits D :=
  fun j => ∑ v ∈ B, f v * (v j:ZMod 2)

def Free (B : Finset (Pt D)) := ∀ f, combination B f = 0 → ∀ v ∈ B, f v = 0

def Spans (B : Finset (Pt D)) (x : Pt D) := ∃ f, combination B f = parity x

variable {B B' : Finset (Pt D)} {x : Pt D}

lemma combination_insert (hx : x ∉ B) (f : Pt D → ZMod 2) (j : Fin D) :
    combination (insert x B) f j = f x * x j + combination B f j :=
  sum_insert hx

lemma spans_self (hx : x ∈ B) : Spans B x := by
  refine ⟨fun v => if v = x then 1 else 0, ?_⟩
  funext j
  simp [combination,ite_mul,hx,parity]

lemma Spans.mono (h : Spans B x) (hb : B ⊆ B') : Spans B' x := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun v => if v ∈ B then f v else 0, ?_⟩
  rw [← hf]
  funext j
  simp only [combination,ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hb]

lemma Free.grow (h : Free B) (hx : ¬Spans B x) : Free (insert x B) := by
  have ht : x ∉ B := fun he => hx (spans_self he)
  intro f hf
  have e (j : Fin D) : f x * x j + combination B f j = 0 := by
    rw [← combination_insert ht]
    exact congrFun hf j
  have hz : f x = 0 := by
    by_contra hn
    apply hx
    refine ⟨fun v => -(f x)⁻¹ * f v,?_⟩
    funext j
    rw [combination, parity]
    simp only [mul_assoc,← mul_sum]
    change -(f x)⁻¹ * combination B f j = _
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans (e j)),neg_mul_neg, ← mul_assoc,
        inv_mul_cancel₀ hn,one_mul]
  have he : combination B f = 0 := by
    funext j
    simpa only [hz,zero_mul,zero_add,Pi.zero_apply] using e j
  intro v hv
  rcases mem_insert.mp hv with hv|hv
  · rwa [hv]
  · exact h f he v hv

theorem extend (h : Free B) (S : Finset (Pt D)) :
    ∃ C : Finset (Pt D), B ⊆ C ∧ C ⊆ B ∪ S ∧ Free C ∧ ∀ x ∈ S, Spans C x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨B,Subset.rfl,subset_union_left,h,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨C,hb,hc,hf,hs⟩ := ih
    have ht : C ⊆ B ∪ insert x S := hc.trans (union_subset_union Subset.rfl (subset_insert _ _))
    by_cases he : Spans C x
    · refine ⟨C,hb,ht,hf,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact he
      · exact hs y hy
    · refine ⟨insert x C,hb.trans (subset_insert _ _),
        insert_subset (mem_union_right _ (mem_insert_self _ _)) ht, hf.grow he,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact spans_self (mem_insert_self _ _)
      · exact (hs y hy).mono (subset_insert _ _)

def extCoeff (B : Finset (Pt D)) (f : B → ZMod 2) (v : Pt D) : ZMod 2 :=
  if hv : v ∈ B then f ⟨v,hv⟩ else 0

def encode (B : Finset (Pt D)) (f : B → ZMod 2) : Bits D := combination B (extCoeff B f)

lemma Free.injective (h : Free B) : Function.Injective (encode B) := by
  intro f g e
  have he : combination B (fun v => extCoeff B f v - extCoeff B g v) = 0 := by
    funext j
    simp only [combination,sub_mul,sum_sub_distrib,Pi.zero_apply,sub_eq_zero]
    exact congrFun e j
  funext v
  simpa [extCoeff,v.property] using sub_eq_zero.mp (h _ he v v.property)

theorem Free.size (h : Free B) : B.card ≤ D := by
  have hc := Fintype.card_le_of_injective _ h.injective
  simp only [Bits,Fintype.card_fun,ZMod.card,Fintype.card_coe,Fintype.card_fin] at hc
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hc

theorem count_parities {S : Finset (Pt D)} (h : ∀ x ∈ S, Spans B x) :
    (S.image parity).card ≤ 2^B.card := by
  have e : S.image parity ⊆ univ.image (encode B) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨f,hf⟩ := h x hx
    refine mem_image.mpr ⟨fun v => f v,mem_univ _,?_⟩
    rw [← hf]
    funext j
    apply sum_congr rfl
    intro v hv
    simp [extCoeff,hv]
  apply (card_le_card e).trans
  simpa only [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_coe] using
    (card_image_le (s:=univ) (f:=encode B))

end Dyadic
end FourTerm
