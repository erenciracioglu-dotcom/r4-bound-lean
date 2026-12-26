module

public import FourTermBound.DVScanMean
public import FourTermBound.DVForecastTransfer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned)

variable (V : Reader I.n d q (b^20000)) (a' : Axis A → ℤ)

open Segment
variable (S : Segment A b) (R : Drawn A) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n)

variable (hq : 0 < q) (hl : (q:ℝ) ≤ exp (b^20000)) (hm : q ∣ cover p w)
  (he : b^40002 ≤ E p) (ht : ∀ z ∈ A.box.sites, TracksAt R z)
  {g : Pt I.n → ℝ} (hg : V.Realizes A g)

variable (h : RealSize p A.a)

def ForecastSide (h : RealSize p A.a) (S : Segment A b) (R : Drawn A) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ exp (b^20000) → q ∣ cover p w →
    ∀ V : Reader I.n d q (b^20000),
      |H.idealAverage V S R - avg I.sites (fun x =>
        S.weight R h x * V.value x (height A x) (junction A x))| ≤ exp (-(b^40001))

variable (hm' : exp (b^20000) ≤ (modulusLimit (budget p w):ℝ))
  (hs : H.ForecastSide h S R)
include call hc hd ha he ht hs hm'

theorem component {τ : Pt I.n → ℂ} (hτ : Twist A (b^20000) τ) (g : ℂ → ℝ)
    (hg : ∀ z, |g z| ≤ ‖z‖) (hl : ∀ z z', |g z-g z'| ≤ ‖z-z'‖) :
    |(avg S.V.support fun z => g (τ (R.R.site z))) -
      avg I.sites (fun x => S.weight R h x * g (τ x))| ≤
      exp (-(b^40001)) + exp (-(b^40001)) := by
  have hb := A.big.trans S.room
  have hb' : 0 ≤ b := by linarith only [hb]
  obtain ⟨q,hq,hq',M,hM⟩ := hτ.read (by positivity) g hg hl
  have hq'' := cover_dvd (p:=p) (w:=w) hq (Nat.cast_le (α:=ℝ) |>.mp (hq'.trans hm'))
  apply (abs_sub_le _ (H.idealAverage M S R) _).trans
  apply add_le_add (H.sampled_ideal call hc hd ha M S R hq hq' hq'' he ht hM)
  have hg' := hs q hq hq' hq'' M
  have e := avg.congr (s:=I.sites) (fun x hx => congrArg (S.weight R h x * ·) (hM x hx))
  rwa [e] at hg'

open ScalarWeight in
theorem direct : Direct R S.V b (S.scalar h R) := by
  intro τ hτ
  have hr := H.component call hc hd ha S R he ht h hm' hs hτ Complex.re Complex.abs_re_le_norm
    (fun z z' => Complex.abs_re_le_norm (z-z'))
  have hi := H.component call hc hd ha S R he ht h hm' hs hτ Complex.im Complex.abs_im_le_norm
    (fun z z' => Complex.abs_im_le_norm (z-z'))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have im {α : Type} (s : Finset α) (f : α → ℂ) :
      (cavg s f).im = avg s (fun x => (f x).im) := by
    rw [cavg,avg,Complex.div_ofReal_im,Complex.im_sum]
  simp only [sampleMean,siteMean,Complex.sub_re,Complex.sub_im,cavg.re,im,Segment.scalar,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  apply (add_le_add hr hi).trans
  have hB := A.big.trans S.room
  rw [← two_mul,← two_mul,← mul_assoc]
  have h₄ : (2:ℝ)*2 ≤ exp 3 := by linarith only [add_one_le_exp 3]
  apply (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hB (by decide : 40000 < 40001),
    one_le_pow₀ (by linarith only [hB] : 1 ≤ b) (n:=40000)]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
