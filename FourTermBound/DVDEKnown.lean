module

public import FourTermBound.DVDEMemory

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DJ
variable {F : Test d k} {g : Orbit n d k} {j : Pt k} {T : Vec d → ℂ}
  {P P' : Progressions n}

open DD DH
open DH.ScalarPartner

variable {w z : Pt n} {l l' : Pt d}

open Control Smoothing
variable {s : Set (Pt n)} {H : Forms n}

open DK Signal.Selection
variable {S : Frame k} {B : ℝ}

def horizontal (g : Orbit n d k) : Forms n :=
  univ.image fun i => fun y => g.X y i

lemma horizontal_forms (g : Orbit n d k) : LinearForms (horizontal g) :=
  LinearForms.image _ _ g.aff

lemma horizontal_lift (h : Together (horizontal g) r z w) (l : Pt d) :
    ∃ l' : Pt d, Bounded ((g.X z-asReal l')-(g.X w-asReal l)) r := by
  have hh (i : Fin d) : ∃ t : ℤ, |g.X z i-g.X w i-t| ≤ r := by
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    exact ⟨t,by simpa only [Nat.cast_one,one_mul] using ht⟩
  choose p hp using hh
  refine ⟨l+p,fun i => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,asReal,asReal,Pi.add_apply,Int.cast_add,
    show g.X z i-((l i:ℝ)+p i)-(g.X w i-l i) = g.X z i-g.X w i-p i by ring]
  exact hp i

def Stable (s : Set (Pt n)) (H : Forms n) (L : ℝ) (f : Pt n → ℂ) :=
  ∀ z ∈ s, ∀ w ∈ s, Together H (exp (-(100*L))) z w →
    ‖f z - f w‖ ≤ exp (-(60*L))

theorem Memory.stable (h : Memory s F g S (b^5) L) (hb : 100 ≤ b)
    (hk : (k:ℝ) ≤ b) (hl : 4*b^6 ≤ L) :
    ∃ U : Forms n, LinearForms U ∧ U.card ≤ k*(n+n+d+1)+d ∧
      ∀ j T, Known S j → DJ.Mode F b j T → Stable s U L (modeValue g j T) := by
  have h₀ : 1 ≤ b := by linarith only [hb]
  have hb' : b ≤ b^5 := le_self_pow₀ h₀ (by decide)
  have hx : b^5 ≤ b^6 := pow_le_pow_right₀ h₀ (by decide)
  have hL : 100 ≤ L := by linarith only [hl,hx,hb',hb]
  have hc : (k:ℝ)*b^5 ≤ b^6 := by
    apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ b^5)).trans
    exact le_of_eq (by ring)
  have hq := (denominator_le (hk.trans hb') h.low).trans
    (exp_monotone (by linarith only [hc,hl] : 4*k*b^5 ≤ L))
  obtain ⟨U,hu,hn,he⟩ := h.collect (denominator_pos S) hq
  refine ⟨U ∪ horizontal g,hu.union (horizontal_forms g),
    (card_union_le _ _).trans (Nat.add_le_add hn (card_image_le.trans (by simp))),?_⟩
  intro j T hj ht z hz w hw hh
  obtain ⟨h₁,h₂⟩ := hh.both
  obtain ⟨l,hl₁⟩ := reduced_base (g.X w)
  obtain ⟨l',hl₂⟩ := horizontal_lift h₂ l
  have hm : exp (-(100*L)) ≤ 1/4 :=
    (exp_monotone (by linarith only [hL] : -(100*L) ≤ -(80*L))).trans (Price.small hL)
  have ha := hj.control (adjusted F.G g z l'-adjusted F.G g w l)
    (hk.trans hb') h.low ht.small (r:=-(70*L))
    (fun i hi => he i hi _ hz _ hw h₁ l l' hl₁ (fun i => (hl₂ i).trans hm))
  have hr : 3*b^5+2*k*b^5 + -(70*L) ≤ -(62*L) := by
    linarith only [hl,hc,hx,hL]
  apply (pair_mode ht (exp_pos _).le hm hl₁ hl₂ (ha.grow (exp_monotone hr))).trans
  have h₃ : exp b * exp (-(100*L)) ≤ exp (-(62*L)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [hl,hL,hx,hb']
  apply le_trans (by linarith only [h₃] : exp b * exp (-(100*L)) + 8*exp (-(62*L)) ≤
    9*exp (-(62*L)))
  apply (mul_le_mul_of_nonneg_right (Price.num hL (by norm_num : (9:ℝ) ≤ 100))
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hL]

end DE
end FourTerm
