module

public import FourTermBound.DVDCBlend

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

variable {σ : ℝ}

lemma Most.provide {α : Type} [Fintype α] [Nonempty α] {P : α → Prop}
    (h : Most ρ P) (hr : ρ < 1) : ∃ x, P x := by
  by_contra! hn
  have he : bad P = fun _ => 1 := funext fun x => ite_eq_right (hn x)
  unfold Most at h
  rw [he,av_const] at h
  exact hr.not_ge h

lemma Linear.mean (h : Linear q R η ρ f) (hR : 1 ≤ R) (hr : ρ < 1) :
    av f ≤ 1+η+η^2 := by
  have hu : Capped (fun _ : G => 1) (R^q) := ⟨fun _ => zero_le_one,fun _ => one_le_pow₀ hR⟩
  obtain ⟨y,hy⟩ := (h _ hu).provide hr
  simp only [step,one_mul,av_const,mul_one] at hy
  exact (av_map (Equiv.addRight y).bijective f).ge.trans hy

lemma averaged (f : G → ℝ) : av (fun h => av (togetherAt f h)) = (av f)^2 := by
  unfold togetherAt
  rw [av_swap]
  have he x : av (fun y => f (x+y)) = av f := av_map (Equiv.addLeft x).bijective _
  simp only [av_mul,he,av_right,sq]

lemma Paired.mean (h : Paired q R η ρ σ f) (hp : Fees q R η ρ σ)
    (hr : ρ < 1) (hs : 0 ≤ σ) (hf : ∀ h, Capped (togetherAt f h) R) :
    av f ≤ 1+2*η := by
  have he := hp.slack
  have hR : 0 ≤ R := zero_le_one.trans hp.base
  have hh := Most.bound (f:=fun h => av (togetherAt f h)) h
    (show 0 ≤ 1+η+η^2 by positivity) hR (fun _ hu => hu.mean hp.base hr)
    (fun y => av_bound (hf y).2)
  rw [averaged] at hh
  have hj := (mul_le_mul_of_nonneg_left (le_self_pow₀ hp.base
    (Nat.mul_pos hp.pos hp.pos).ne') hs).trans hp.roots
  by_contra! ht
  nlinarith only [hh,hj,he,sq_nonneg η,
    mul_pos (sub_pos.mpr ht) (show 0 < av f + (1+2*η) by linarith only [ht,he])]

end DC
end FourTerm
