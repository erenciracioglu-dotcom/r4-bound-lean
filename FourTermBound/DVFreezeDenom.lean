module

public import FourTermBound.DVDHRealize
public import FourTermBound.DVDHInitial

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

variable {L B : ℝ} {g : Orbit n A.d A.k} {K₀ : Vec A.d →ₗ[ℝ] Vec A.d}
  {P : DI.Sample.Path n J.n} {R : Rule (DI.Sample.Path n J.n)}

def hasTop (J : Box) (b L : ℝ) (A : DI.Item) (w : Pt n → ℝ) (g : Orbit n A.d A.k)
    (K₀ : Vec A.d →ₗ[ℝ] Vec A.d) (P : DI.Sample.Path n J.n) :=
  ∃ (g₀ : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2)) (q : ℕ),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g₀ ∧
    Nonempty (Top A.F (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z) J L g K₀ q P g₀)

def denominators (L : ℝ) := Icc 1 ⌊exp L⌋₊

lemma hasTop.expand (hb : 100 ≤ b) (hf : Data A.F b) (hl : b ≤ L) (hB : 8*L ≤ B)
    (hk : Param K₀ L) (h₀ : g.X 0 = 0) (hs : hasTop J b L A w g K₀ P) :
    ∃ q ∈ denominators L, initial J b B A w g (DH.expand A.k q K₀) P := by
  obtain ⟨g₀,D,q,hw,⟨T⟩⟩ := hs
  obtain ⟨W,u,hW,hu,he⟩ := T.realize hb hf hl hB hk h₀
  exact ⟨q,mem_Icc.mpr ⟨T.positive,Nat.le_floor T.denom⟩,
    g₀,D,W,u,hw,hW,hu,fun y _ => he y⟩

lemma cost_denominators (hp : 0 < L) (hB : 8*L ≤ B) :
    ((denominators L).card:ℝ)*exp (-B) < exp (-L) := by
  have h : ((denominators L).card:ℝ) ≤ exp L := by
    rw [denominators,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (exp_pos L).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  linarith only [hp,hB]

lemma fixed_denom (hb : 100 ≤ b) (hf : Data A.F b) (hl : b ≤ L) (hB : 8*L ≤ B)
    (hk : Param K₀ L) (h₀ : g.X 0 = 0) (hs : exp (-L) ≤ R.prob (hasTop J b L A w g K₀)) :
    ∃ q, exp (-B) ≤ R.prob (initial J b B A w g (expand A.k q K₀)) := by
  obtain ⟨q,_,hq⟩ := Rule.pigeonhole (fun q => initial J b B A w g (expand A.k q K₀))
    (fun _ _ h => hasTop.expand hb hf hl hB hk h₀ h)
    ((cost_denominators (by linarith only [hb,hl]) hB).trans_le hs)
  exact ⟨q,hq.le⟩

end DH
end FourTerm
