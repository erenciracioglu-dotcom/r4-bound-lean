module

public import FourTermBound.DVDFResidueLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


omit [Fintype β] [DecidableEq β] in
lemma reduce_mem (hq : 0 < q) (A : DI.Sample.Path n m) : reduce q A ∈ roads n m q :=
  mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => rems_mem hq _,rems_mem hq _⟩

lemma channels_coupled (h : System L) (U : Fin n → ℕ) (V : Progressions n)
    (hc : ∀ i, Channel (sites n L i) (paths n m L i) (row S.step (L i))) :
    (sampler L B U S V).Coupled :=
  ⟨Link.canonical _ rfl,fun i _ => hc i,fun _ _ i _ => rems_mem (h.pos i) _,
    fun _ _ i _ => reduce_mem (h.pos i) _⟩

/-- The arithmetic inputs for a single physical cell. The means, score,
observations and conditional rows are all fixed in the definitions. -/
structure Realized (L : β → ℕ) (B : ℝ) (U : Fin n → ℕ) (S : Progressions m)
    (V : Progressions n) (M : Finset ℕ) : Prop where
  family : Family L B
  site : Precision (sites n L) (uniform V.box.sites) (observation L) B 2
  path : Precision (paths n m L) (uniform (choices m U ×ˢ V.box.sites))
    (fun A i => reduce (L i) A) B 2
  channels : ∀ i, Channel (sites n L i) (paths n m L i) (row S.step (L i))
  gain : ∃ t : Finset β, t.card ≤ allowance B ∧ ∀ i, i ∉ t →
    Contracts (sites n L i) (paths n m L i) (row S.step (L i)) ((B^16)⁻¹)
  formula : Identifies L B U S V M

lemma Realized.chart (h : Realized L B U S V M) :
    Chart (sampler L B U S V) L V B := by
  have hb := h.site.large
  refine ⟨h.family,⟨h.site,h.path,channels_coupled h.family.toSystem U V h.channels,
    Nat.le_ceil _,?_⟩,rfl,rfl,rfl⟩
  change (⌈B^16⌉₊:ℝ) ≤ 2*B^16
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ B^16 by positivity),
    one_le_pow₀ (show 1 ≤ B by linarith only [hb]) (n:=16)]

lemma Realized.signed (h : Realized L B U S V M) (a d : Pt n → ℝ) (c l : ℝ)
    (φ : Slopes n m → Pt n → ℝ) :
    Translate.perCell U S V M (fun x => a x-(1+c)*l*d x) φ =
    (sampler L B U S V).compare (weight V a) (weight V d) (test V φ) c l := by
  let P := sampler L B U S V
  let K := (1+c)*l
  have hh := P.pairing_scale (weight V d) (test V φ) (-K) 1
  simp only [one_mul,mul_one] at hh
  have he : weight V (fun x => a x-(1+c)*l*d x) =
      fun x => weight V a x + -K * weight V d x := by
    ext x
    simp only [weight,K,neg_mul,sub_eq_add_neg]
  rw [h.formula,he,h.chart.initial.joint.lists.site_add,Link.compare]
  change P.pairing _ _ + P.pairing _ _ = P.pairing _ _ - K*P.pairing _ _
  rw [hh,neg_mul,sub_eq_add_neg]


end DF.Residues
end FourTerm
