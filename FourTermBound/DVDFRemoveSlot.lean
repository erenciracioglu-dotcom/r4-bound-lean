module

public import FourTermBound.DVDFDual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {κ α β δ : Type} [Fintype κ] [DecidableEq κ]
  {i j : κ} {S : Finset κ}

abbrev Rest (i : κ) := ↥(univ.erase i)

def put (i : κ) (b : α) (v : Rest i → α) (j : κ) :=
  if h : j ∈ univ.erase i then v ⟨j,h⟩ else b

def cut (i : κ) (z : κ → α) (j : Rest i) := z j

lemma put_self (i : κ) (b : α) (v : Rest i → α) : put i b v i = b :=
  dite_eq_right (notMem_erase i _)

lemma put_other (i : κ) (b : α) (v : Rest i → α) (j : Rest i) : put i b v j = v j :=
  dite_eq_left j.property

lemma rebuild (i : κ) (z : κ → α) : put i (z i) (cut i z) = z := by
  ext j
  by_cases he : j = i
  · subst j
    rw [put_self]
  exact put_other i _ (cut i z) ⟨j,mem_erase.mpr ⟨he,mem_univ _⟩⟩

lemma put_map (i : κ) (b : α) (v : Rest i → α) (f : α → β) :
    f ∘ put i b v = put i (f b) (f ∘ v) := by
  ext j
  simp only [comp_apply,put]
  split <;> rfl

lemma put_update (i : κ) (b : α) (v : Rest i → α) (j : Rest i) (a : α) :
    put i b (update v j a) = update (put i b v) j.val a := by
  ext l
  by_cases he : l = j.val
  · subst l
    rw [put_other,update_self,update_self]
  rw [update_of_ne he,put,put]
  split
  · exact update_of_ne (fun h => he (congrArg Subtype.val h)) _ _
  rfl

lemma put_prod (i : κ) (f : κ → ℝ) : ∏ j, f j = f i * ∏ j : Rest i, f j.val := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact congrArg (f i * ·) (prod_attach (univ.erase i) f).symm

lemma without (i : κ) : Fintype.card (Rest i) + 1 = Fintype.card κ := by
  rw [Fintype.card_coe,card_erase_add_one (mem_univ i),card_univ]

lemma put_total (m : Measure α) (i : κ) (b : α) (f : (κ → α) → ℝ) (v : Rest i → α)
    (T : Finset (Rest i)) :
    total (fun _ => m) (T.image Subtype.val) f (put i b v) =
      total (fun _ => m) T (fun w => f (put i b w)) v := by
  induction T using Finset.induction_on generalizing v with
  | empty => simp only [image_empty,empty]
  | @insert j T hj ih =>
    have hn : j.val ∉ T.image Subtype.val := by
      intro h
      obtain ⟨k,hk,he⟩ := mem_image.mp h
      exact hj (Subtype.ext he ▸ hk)
    rw [image_insert,outer _ hn,outer _ hj]
    simp only [one,← put_update,ih]

end DF.Tensor
end FourTerm
