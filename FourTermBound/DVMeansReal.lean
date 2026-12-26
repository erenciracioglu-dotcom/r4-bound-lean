module

public import FourTermBound.DVInputLoads

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DT
variable {α : Type} {j s n : ℕ} (A : Finset (Pt j)) (J : Progressions s) (V : Progressions n)

lemma mean.congr {f g : Pt j → Pt s → Pt n → ℝ}
    (h : ∀ i ∈ A, ∀ u ∈ J.support, ∀ v ∈ V.support, f i u v = g i u v) :
    mean A J V f = mean A J V g :=
  avg.congr fun i hi => avg.congr fun u hu => avg.congr fun v hv => h i hi u hu v hv

lemma mean.mul (c : ℝ) (f : Pt j → Pt s → Pt n → ℝ) :
    mean A J V (fun i u v => c*f i u v) = c * mean A J V f := by
  simp only [mean,avg.mul]

lemma mean.rule (Q : Rule α) (f : α → Pt j → Pt s → Pt n → ℝ) :
    Q.apply (fun z => mean A J V (f z)) =
      mean A J V (fun i u v => Q.apply (fun z => f z i u v)) := by
  unfold mean
  rw [Q.avg_comm A (fun i z => avg J.support (fun u => avg V.support (f z i u)))]
  apply avg.congr
  intro i _
  rw [Q.avg_comm J.support (fun u z => avg V.support (f z i u))]
  exact avg.congr fun u _ => Q.avg_comm V.support (fun v z => f z i u v)

lemma mean.close {f g : Pt j → Pt s → Pt n → ℝ} {c : Pt j → Pt s → Pt n → ℝ}
    (h : ∀ i ∈ A, ∀ u ∈ J.support, ∀ v ∈ V.support, |f i u v-g i u v| ≤ c i u v) :
    |mean A J V f - mean A J V g| ≤ mean A J V c := by
  unfold mean
  rw [← avg.sub]
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro i hi
  rw [← avg.sub]
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro u hu
  rw [← avg.sub]
  exact (avg.abs_le_avg _ _).trans (avg.mono (h i hi u hu))

variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} (S : Setup p w U m k)

def Setup.costAt (b : Pt I.n → ℝ) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  b i * S.weight i u v 1

lemma Setup.paid (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p)
    {b : Pt I.n → ℝ} (h : ∀ i ∈ I.sites, 0 ≤ b i) :
    mean I.sites S.J S.V (S.costAt b) ≤ exp (2*B p^3) * avg I.sites b := by
  rw [← avg.mul]
  apply avg.mono
  intro i hi
  unfold Setup.costAt
  simp only [avg.mul]
  rw [mul_comm (b i)]
  exact mul_le_mul_of_nonneg_right (S.weight_bound hx hd i) (h i hi)

end DT
end FourTerm
