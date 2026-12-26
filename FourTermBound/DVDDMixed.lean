module

public import FourTermBound.DVGeometric
public import FourTermBound.DVGapDense

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
open scoped ComplexConjugate
namespace DD
variable {N U q D : ℕ} {θ L b c r s t : ℝ}
  {f : Pt 1 → ℤ → ℝ}

abbrev strip (N : ℕ) (hp : 0 < N) : Box := ⟨1,fun _ => N,fun _ => hp⟩

def Mixed (f : Pt 1 → ℤ → ℝ) (θ : ℝ) :=
  ∀ (x : Pt 1) (a b : ℤ), f (x+axis 0) a - f (x+axis 0) b =
    ((a:ℝ)-b)*θ + (f x a - f x b)

def block (hp : 0 < N) (U : ℕ) (f : Pt 1 → ℤ → ℝ) :=
  cavg (strip N hp).sites fun x => cavg (band U) fun z => wave (f x z)

def along (hp : 0 < N) (f : Pt 1 → ℤ → ℝ) (a b : ℤ) :=
  ‖cavg (strip N hp).sites fun x => wave (f x a - f x b)‖

lemma along_bound (hp : 0 < N) (f : Pt 1 → ℤ → ℝ) (a b : ℤ) :
    along hp f a b ≤ 1 :=
  cavg.norm_le ⟨_,(strip N hp).origin⟩ (fun _ _ => (wave.norm _).le)

lemma Mixed.bound (h : Mixed f θ) (hp : 0 < N) (a b : ℤ) :
    along hp f a b * |residual (((a:ℝ)-b)*θ)| ≤ 1/(N:ℝ) := by
  apply geometric (I:=strip N hp) (i:=(0:Fin 1)) (f:=fun x => wave (f x a - f x b))
  · exact fun _ => (wave.norm _).le
  intro x
  exact (congrArg wave (h x a b)).trans (wave.add _ _)

lemma average_along (hp : 0 < N) (U : ℕ) (f : Pt 1 → ℤ → ℝ) :
    ‖block hp U f‖^2 ≤ avg (band U) (fun a => avg (band U) (fun b => along hp f b a)) := by
  rw [avg.commute]
  simpa only [block,along,wave.sub] using
    corr_bound (band U) (strip N hp).sites ⟨_,(strip N hp).origin⟩ (fun x a => wave (f x a))

lemma many_values {α : Type} {g : α → ℝ} {S : Finset α}
    (hs : S.Nonempty) (hr : 0 ≤ r) (hg : ∀ x ∈ S, g x ≤ 1) (hh : r+r < avg S g) :
    r < ((S.filter fun x => r ≤ g x).card:ℝ)/S.card := by
  have hu : avg S g ≤ avg S (fun x => (if r ≤ g x then 1 else 0) + r) := by
    apply avg.mono
    intro x hx
    split
    · linarith only [hg x hx,hr]
    · rename_i hn
      linarith only [hn]
  rw [avg.add,avg.const hs] at hu
  have he : avg S (fun x => if r ≤ g x then 1 else 0) =
      ((S.filter fun x => r ≤ g x).card:ℝ)/S.card := by
    rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  linarith only [hu,hh,he]

end DD
end FourTerm
