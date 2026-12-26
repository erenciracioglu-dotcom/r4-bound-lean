module

public import FourTermBound.DVDHChoose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable (hm : 100 ≤ M) (hq : 0 < q) (hu : q ≤ M)

lemma per_axis (n : ℕ) : (Parts.split n hm hq hu).starts.card ≤ M^4 := by
  unfold Parts.split
  split
  · simp only [Parts.big,pool_size hq]
    calc
      _ ≤ M*M := Nat.mul_le_mul_left _ hu
      _ ≤ M^4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  · simp only [Parts.small,card_range]
    omega

def portionList (S : Progressions m) :=
  let W := plan S hq hm hu
  W.starts.image W.piece

lemma portions (S : Progressions m) :
    (portionList hm hq hu S).card ≤ (M^4)^m := by
  apply card_image_le.trans
  rw [Plan.starts,Fintype.card_piFinset]
  have he : (M^4)^m = ∏ _i : Fin m, M^4 := by simp
  rw [he]
  exact prod_le_prod (fun i _ => per_axis hm hq hu (S.len i))

def allSlices (S : Progressions m) :=
  (Icc 1 M).attach.biUnion fun i =>
    portionList hm (mem_Icc.mp i.property).1 (mem_Icc.mp i.property).2 S

lemma count (S : Progressions m) :
    (allSlices hm S).card ≤ M*(M^4)^m := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g:=fun _ => (M^4)^m)
    (fun i _ => portions hm (mem_Icc.mp i.property).1 (mem_Icc.mp i.property).2 S)).trans
  simp [card_attach,Nat.card_Icc]

lemma listed (S : Progressions m) {x : Fin m → ℕ}
    (hx : x ∈ (plan S hq hm hu).starts) :
    (plan S hq hm hu).piece x ∈ allSlices hm S := by
  exact mem_biUnion.mpr ⟨⟨q,mem_Icc.mpr ⟨hq,hu⟩⟩,mem_attach _ _,mem_image.mpr ⟨_,hx,rfl⟩⟩

end DH
end FourTerm
