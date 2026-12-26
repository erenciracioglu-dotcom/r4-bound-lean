module

public import FourTermBound.DVDCPlane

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

variable {A B C D : Form G}

lemma neutral (q : ℕ) (hc : 1 ≤ c) : Control q c (fun _ : G => 1) := by
  refine ⟨⟨fun _ => zero_le_one,fun _ => one_le_pow₀ hc,by rw [av_const]; exact hc⟩,
    by rw [av_const]; linarith only [hc],?_⟩
  intro d
  have he : square d 1 1 = 1 := by cases d <;> norm_num [square]
  simp only [grid,energy,corner,he,prod_const_one,av_const]
  exact one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hc))

lemma Control.product (ha : Control q c a) (hb : Control q c b) :
    1 - 2*(c-1) ≤ av a * av b := by
  have pp := av_nonneg ha.pos
  have pq := av_nonneg hb.pos
  by_cases hc : c ≤ 2
  · have hh := mul_le_mul ha.lower hb.lower (by linarith only [hc]) pp
    linarith only [hh,sq_nonneg (c-1)]
  linarith only [mul_nonneg pp pq,hc]

def count (A B C D : Form G) (a b f g : G → ℝ) :=
  av fun x => a (A x)*b (B x)*f (C x)*g (D x)

variable (h : Quad A B C D) (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
  (ha : Control q c a) (hb : Control q c b) (hf : Control q c f) (hg : Control q c g)

include h hq he hc ha hb hf hg in
lemma Quad.mix (d : Bool) :
    av (fun x => a (A x)*b (B x)*coupled d (f (C x)) (g (D x))) ≤ c^6 := by
  rw [← av_map h.ab.axes.symm.bijective,av_pair]
  simp only [h.ab.axes_left,h.ab.axes_right,mul_assoc]
  exact h.rebase.bound hq he hc ha hb hf hg d

include h hq he hc ha hb hf hg in
lemma Quad.upper : count A B C D a b f g ≤ c^6 := by
  simpa only [count,coupled,Bool.false_eq_true,ite_false,mul_assoc] using
    h.mix hq he hc ha hb hf hg false

include h hq he hc ha hb hf hg in
lemma Quad.deficit :
    3*(av a * av b) + 3*av (fun x => a (A x)*b (B x)*f (C x)) +
      3*av (fun x => a (A x)*b (B x)*g (D x)) - 8*c^6 ≤ count A B C D a b f g := by
  have hs := h.mix hq he hc ha hb hf hg true
  have hh (u v w : ℝ) : 8*(u * coupled true v w) = 3*u + 3*(u*v) + 3*(u*w) - u*v*w := by
    simp only [coupled,ite_true]
    ring
  have hp := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8)
  rw [← av_mul] at hp
  simp only [hh,av_sub,av_add,av_mul,h.ab.mean] at hp
  unfold count
  linarith only [hp]

end DC
end FourTerm
