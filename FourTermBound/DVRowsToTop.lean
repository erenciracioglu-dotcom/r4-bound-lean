module

public import FourTermBound.DVFixedRows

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

open Signal.Selection DJ
variable {L B : ℝ} {H₀ : AddSubgroup (Vec k)} {S₀ : DK.Frame k}
  {K₀ : Vec d →ₗ[ℝ] Vec d} {Y : Pt n → Vec k} {X : Line n d}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k}

namespace RowData
variable (T : RowData F H₀ J L X S₀ Y K₀ P g₀) (C : FixedRows F L X S₀ Y K₀)

include C in
lemma sizes (hB : (4*(k:ℝ)+2)*L ≤ B) :
    ((denominator S₀*T.q:ℕ):ℝ) ≤ exp B ∧
    ∀ y ∈ J.sites, Phase.InRange (pointAt T.left y) B := by
  have hp : 0 ≤ L := (Nat.cast_nonneg _).trans C.dim
  have hm : 0 ≤ (k:ℝ)*L := by positivity
  constructor
  · rw [Nat.cast_mul]
    refine (mul_le_mul (denominator_le C.dim C.good) T.denom
      (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hB,hp]
  intro y hy
  obtain ⟨hx,hz⟩ := T.bound y hy
  exact ⟨fun i => (hx i).trans (exp_monotone (by linarith only [hB,hp,hm])),
    fun i => (inv_bound C.dim C.good hz i).trans (exp_monotone
      (by linarith only [hB,hm]))⟩

include T in
theorem solve (hB : (4*(k:ℝ)+2)*L ≤ B) :
    ∃ q, Nonempty (Top F H₀ J B (ambient X S₀ C.ambientZ) K₀ q P g₀) := by
  obtain ⟨r⟩ := T.ratio
  obtain ⟨hd,hs⟩ := T.sizes C hB
  exact ⟨denominator S₀*T.q,⟨{
    e := T.left
    r₀ := T.right
    θ := T.a
    affine := line_affine T.a
    small := hs
    positive := Nat.mul_pos (denominator_pos S₀) T.positive
    denom := hd
    rat := r
    iso := fun u v => T.kernel _ (C.iso u v)
    commute := fun u x => T.kernel _ (C.commute u x)
    relation := T.relation C
  }⟩⟩

end RowData

end DH
end FourTerm
