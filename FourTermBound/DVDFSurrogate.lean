module

public import FourTermBound.DVDFEmpirical
public import FourTermBound.DVDFChoose
public import FourTermBound.DVDFWeighted

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DF.Mesh
variable {I : Box}  {a b : ℝ}

variable {X Y : Pt I.n} {V : Progressions I.n}

open DF.Fourier Smoothing
namespace Partition
variable {M : Finset ℕ} {f : Pt I.n → ℝ}
variable (P : Partition I b)


def surrogate (M : Finset ℕ) (f : Pt I.n → ℝ) :=
  DI.Sample.onBox I fun x => approx (P.block x).support M f x

def remainder (M : Finset ℕ) (f : Pt I.n → ℝ) (x : Pt I.n) :=
  DI.Sample.onBox I f x - P.surrogate M f x

lemma same (hy : Y ∈ (P.block X).support) :
    (P.block Y).support = (P.block X).support := by
  rw [P.support] at hy
  rw [P.support,P.support,(mem_filter.mp hy).2]

lemma on_block (hy : Y ∈ (P.block X).support) (M : Finset ℕ) (f : Pt I.n → ℝ) :
    P.surrogate M f Y = approx (P.block X).support M f Y := by
  rw [surrogate,DI.Sample.onBox,ite_eq_left (P.subset X hy),P.same hy]

lemma on_block_diff (hy : Y ∈ (P.block X).support) (M : Finset ℕ) (f : Pt I.n → ℝ) :
    P.remainder M f Y = f Y - approx (P.block X).support M f Y := by
  rw [remainder,P.on_block hy,DI.Sample.onBox,ite_eq_left (P.subset X hy)]

lemma refined (X : Pt I.n) (q : ℕ) :
    I.sites.filter (fun Y => (P.label Y,rems q Y) = (P.label X,rems q X)) =
      selected (P.block X).support q X := by
  ext y
  simp only [selected,P.support,mem_filter,Prod.mk.injEq,and_assoc]

lemma off (M : Finset ℕ) (f : Pt I.n → ℝ) : Paths.Off I.sites (P.remainder M f) := by
  intro x hx
  simp [remainder,surrogate,DI.Sample.onBox,hx]

variable (h : Moduli b M) (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
  (hl : I.Long (b^22)) (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1)
include h hb hn hl hf

lemma cap (x : Pt I.n) : |P.surrogate M f x| ≤ exp (b^20) := by
  by_cases hx : x ∈ I.sites
  · rw [P.on_block (P.self hx)]
    exact h.cap hb hn rfl (P.long hl x) (fun _ hy => hf _ (P.subset _ hy)) (P.self hx)
  simp only [surrogate,DI.Sample.onBox,ite_eq_right hx,abs_zero]
  exact (exp_pos _).le

lemma cost : Paths.energy I.sites (P.remainder M f) ≤ 10 := by
  by_contra! bad
  obtain ⟨x,_,he⟩ := avg.class_select P.label ⟨_,I.origin⟩ bad
  rw [← P.support] at he
  apply he.not_ge
  apply le_trans _ (h.cost hb hn (V:=P.block x) rfl (P.long hl x)
    (fun y hy => hf y (P.subset x hy)))
  exact (avg.congr (fun y hy => congrArg (fun a : ℝ => a^2) (P.on_block_diff hy M f))).le

theorem valid : Paths.Residual I b P.label (P.remainder M f) := by
  refine ⟨P.off M f,P.cost h hb hn hl hf,fun _ hx _ hy he => P.close hx hy he,?_⟩
  intro q hq ht x _
  rw [P.refined]
  apply le_trans _ (h.cancel hb hn (V:=P.block x) rfl (P.long hl x)
    (fun y hy => hf y (P.subset x hy)) hq ht x)
  exact (congrArg (fun a : ℝ => |a|) (avg.congr (fun y hy =>
    P.on_block_diff (mem_filter.mp hy).1 M f))).le

end Partition

end DF.Mesh
end FourTerm
