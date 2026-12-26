module

public import FourTermBound.DVDCPairCount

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

variable (h : Quad A B C D) (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
  (ha : Control q c a) (hb : Control q c b) (hf : Control q c f) (hg : Control q c g)

include h hq he hc ha hb hf in
lemma Quad.triple :
    1 - 15*(c-1) - 8*(c^6-1) ≤ av (fun x => a (A x)*b (B x)*f (C x)) := by
  have ht := h.third.deficit hq he hc ha (neutral q hc) hb hf
  simp only [count,mul_one,av_const,h.ab.mean,h.ac.mean] at ht
  linarith only [ht,ha.lower,ha.product hb,ha.product hf]

include h hq he hc ha hb hf hg in
lemma Quad.lower :
    1 - 152*(c^6-1) ≤ count A B C D a b f g := by
  have hu := h.deficit hq he hc ha hb hf hg
  have ht := h.triple hq he hc ha hb hf
  have hs : Quad A B D C := ⟨h.ab,h.ad,h.ac,h.bd,h.bc,h.cd.swap⟩
  have hv := hs.triple hq he hc ha hb hg
  linarith only [hu,ht,hv,ha.product hb,le_self_pow₀ hc (by decide : (6:ℕ) ≠ 0)]

include h hq he hc ha hb hf hg in
theorem Quad.accurate :
    |count A B C D a b f g - 1| ≤ 152*(c^6-1) := by
  rw [abs_le]
  constructor
  · linarith only [h.lower hq he hc ha hb hf hg]
  linarith only [h.upper hq he hc ha hb hf hg,one_le_pow₀ hc (n:=6)]

end DC
end FourTerm
