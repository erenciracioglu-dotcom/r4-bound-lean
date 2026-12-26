module

public import FourTermBound.DVMixedScales
public import FourTermBound.DVRowShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}
variable {k : ℝ} {d D : ℕ} {U : Fiber I d} {r : Pt d} {a c : κ → ℤ}
variable {F : Panel I.n κ → ℂ}

def SplitWeight (a c : κ → ℤ) {n : ℕ} (F : Panel n κ → ℂ) : Prop :=
  ∀ i j : Fin n, ∀ X : Panel n κ, ∃ α β : ℕ → ℂ, (∀ y, ‖α y‖ ≤ 1) ∧ (∀ z, ‖β z‖ ≤ 1) ∧
    ∀ y z, F (X + stepRow i a y + stepRow j c z) = α y * β z

def Delta (U : Fiber I d) (D : ℕ) (r : Pt d) (a c : κ → ℤ) (φ : Panel I.n κ → ℝ) :=
  ∀ i j X y z, φ (X + stepRow i a y + stepRow j c z) - φ (X + stepRow i a y) -
    (φ (X + stepRow j c z) - φ X) = (z:ℝ)*(mixed U r i j / D)*y

lemma double_step (h : Rows I S b) (hb : 100 ≤ b) (i j : Fin I.n)
    {y z : ℕ} (hy : (y:ℝ)*exp (b^2) ≤ I.H i) (hz : (z:ℝ)*exp (b^2) ≤ I.H j)
    (ha : ∀ t, |(a t:ℝ)| ≤ exp b) (hc : ∀ t, |(c t:ℝ)| ≤ exp b)
    (hf : ∀ X, ‖F X‖ ≤ 1) :
    ‖cavg (avg.rectangle S) (fun X => F (X + stepRow i a y + stepRow j c z))
      - cavg (avg.rectangle S) F‖ ≤ exp (-b)/2 := by
  have h₁ := h.displace hb i a hy ha (fun X => F (X+stepRow j c z)) (fun _ => hf _)
  have h₂ := h.displace hb j c hz hc F hf
  have hh := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans_eq (by ring)

theorem two_shifts (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hr : smallRow r (exp k))
    (hz : ∃ z, U.W.mem z ∧ rowValue r z ≠ 0)
    (ha : ∀ t, |(a t:ℝ)| ≤ exp b) (hc : ∀ t, |(c t:ℝ)| ≤ exp b)
    (hf : ∀ X, ‖F X‖ ≤ 1) (hw : SplitWeight a c F)
    {φ : Panel I.n κ → ℝ} (hp : Delta U D r a c φ) :
    ‖cavg (avg.rectangle S) (fun X => F X * wave (φ X))‖ ≤ exp (-b) := by
  obtain ⟨i,j,M,N,hM,hN,hm,hn,hg⟩ := visible_at_scale hb hn hD hd hk hi h hr hz
  let s := avg.rectangle S
  let f := fun X => F X * wave (φ X)
  let g := fun (X : Panel I.n κ) y z => f (X + stepRow i a y + stepRow j c z)
  let w := cavg s (fun X => cavg (range M) (fun y => cavg (range N) (g X y)))
  have h₁ : ‖w‖ ≤ exp (-b)/2 := by
    apply cavg.norm_le hs.present
    intro X _
    obtain ⟨α,β,hα,hβ,he⟩ := hw i j X
    let u := fun y => α y * wave (φ (X+stepRow i a y))
    let v := fun z => β z * wave (φ (X+stepRow j c z)-φ X)
    have eq : g X = rectangle (mixed U r i j/D) u v := by
      funext y z
      have ht := hp i j X y z
      have e : φ (X+stepRow i a y+stepRow j c z) =
          φ (X+stepRow i a y) + (φ (X+stepRow j c z)-φ X) +
          (z:ℝ)*(mixed U r i j/D)*y := by linarith only [ht]
      simp only [g,f,he,e,wave.add,rectangle,u,v,tone]
      ring
    rw [eq]
    apply hg
    · intro y
      simpa only [u,norm_mul,wave.norm,mul_one] using hα y
    · intro z
      simpa only [v,norm_mul,wave.norm,mul_one] using hβ z
  have h₂ : ‖w-cavg s f‖ ≤ exp (-b)/2 := by
    have hm' : (range M).Nonempty := ⟨_,mem_range.mpr hM⟩
    have hn' : (range N).Nonempty := ⟨_,mem_range.mpr hN⟩
    unfold w
    rw [cavg.comm,← cavg.const hm' (cavg s f)]
    apply cavg.dist hm'
    intro y hy
    rw [cavg.comm,← cavg.const hn' (cavg s f)]
    apply cavg.dist hn'
    intro z hz'
    have h₃ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hy).le) (exp_pos _).le).trans hm
    have h₄ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hz').le) (exp_pos _).le).trans hn
    apply double_step hs hb i j h₃ h₄ ha hc (F:=f)
    intro X
    simpa only [f,norm_mul,wave.norm,mul_one] using hf X
  change ‖cavg s f‖ ≤ _
  linarith only [h₁,h₂,(abs_le.mp (abs_norm_sub_norm_le w (cavg s f))).1]

end DM
end FourTerm
