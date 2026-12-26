module

public import FourTermBound.DVDFComparison
public import FourTermBound.DVDFReplace

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DE.Branch
namespace DF
variable {I J : Box} {n m d k N D q : ℕ} {a b c u : ℝ}
  {V : Progressions I.n} {o p : Pt I.n} {F : Test d k} {g : Orbit I.n d k}

open DI DI.Sample
attribute [local irreducible] npowRec

variable {U : Fin I.n → ℕ} {W : Progressions I.n} {A : Item}
  {f s r : Pt I.n → ℝ} {G : Orbit I.n A.d A.k}

variable {ask : ℕ → ℕ → Prop} {S : Progressions J.n} {t : ℕ}

open Mesh.Partition
variable {ω : DI.Sample.Path I.n J.n → ℝ}


lemma physical_blocks (hb : 100 ≤ b) (P : Mesh.Partition I (scalarCost b)) (x : Pt I.n) :
    Physical I b (P.block x) := by
  have ht : scalarCost b ≤ refScale b^3 := by
    apply (scalar_power hb).trans
    rw [refScale,← pow_mul]
    exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)
  have he : 700*scalarCost b ≤ refScale b^10 := by
    have hh := base hb
    linarith only [ht,room hh (by decide : 3 < 10),basic hh (by decide : 0 < 3),hh]
  exact ⟨rfl,P.subset _,fun i => le_trans
    (mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg he)) (Nat.cast_nonneg _))
    (P.side x i).1⟩

lemma objective (I : Box) (U : Fin I.n → ℕ) (S : Progressions J.n)
    (ω : DI.Sample.Path I.n J.n → ℝ) (f : Pt I.n → ℝ)
    (A : Item) (G : Orbit I.n A.d A.k) (a : ℝ) :
    (rule I J.n U).apply (fun z => ω z * carried A G S (against I f a) z) =
      score I U S ω (onBox I (fun x => f x * G.test A.F x)) -
        a*score I U S ω (onBox I (G.test A.F)) := by
  rw [score,score,← Rule.mul,← Rule.sub]
  apply Rule.congr
  intro z _
  rw [mul_left_comm a,← mul_sub]
  congr 1
  rw [carried,Paths.sampled,Paths.sampled,← avg.mul,← avg.sub]
  apply avg.congr
  intro t _
  simp only [against,onBox]
  split <;> ring

/-- Only the projected contribution on the physical partition remains.
The finite frequency family may include additional moduli within the given budget. -/
def Projected (D : ℕ) (c : ℝ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (S : Progressions J.n) (b : ℝ),
    (D:ℝ) ≤ b → Ranges I J N U b → b^5000000 ≤ log N →
    Settings I J N U S (scalarCost b) →
    ∀ (f : Pt I.n → ℝ) (A : Item) (G : Orbit I.n A.d A.k) (u : ℝ),
      (∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) → Data A.F b → exp (-scalarCost b) ≤ u → u ≤ 2 →
      (∀ V : Progressions I.n, Slice (scalarCost b ^ 15) I V →
        A.score V (fun x => f x-u) G ≤ exp (-(scalarCost b ^ 15))) →
      Control I b c u (fun x => f x * G.test A.F x) (G.test A.F) →
      ∀ P : Mesh.Partition I (scalarCost b), (∀ x, Physical I b (P.block x)) →
      ∀ ω : DI.Sample.Path I.n J.n → ℝ, (∀ z, 0 ≤ ω z ∧ ω z ≤ 1) →
      ∃ M, Fourier.Moduli (scalarCost b) M ∧
        score I U S ω (P.surrogate M (fun x => f x * G.test A.F x)) -
        (1+c)*u*score I U S ω (P.surrogate M (G.test A.F)) ≤ exp (-(4*scalarCost b))

theorem Projected.comparison (h : Projected D c) (hc : 0 < c) (hc' : c ≤ 1) :
    Comparison D c := by
  intro I J N U S b hD hr hl hs f A G u hf hg hu hu' hV ht ω hw
  have hb := hr.large
  have hh := hb.trans (cost_grows hb)
  let P := Mesh.choose hh (long_axes hs hh)
  obtain ⟨M,hm,he⟩ := h I J N U S b hD hr hl hs f A G u hf hg hu hu' hV ht P
    (physical_blocks hb P) ω hw
  have hp := (exp_pos _).trans_le hu
  have ha : (1+c)*u ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right hc' hp.le,hu']
  rw [objective (J:=J)]
  exact P.replace hm hh hs
    (fun x hx => ⟨(ht.1 x hx).1,(ht.1 x hx).2.1.trans (ht.1 x hx).2.2⟩)
    (fun _ _ => A.F.cap _ _) hw (by positivity) ha he

end DF
end FourTerm
