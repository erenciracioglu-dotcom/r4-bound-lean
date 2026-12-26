module

public import FourTermBound.DVDFDominance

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


variable {ask : ℕ → ℕ → Prop} {v : ℝ}

/-- The two normalization bounds used after fixing a path cylinder.
The last inequality retains the slack in the signed difference. -/
structure Caps (b c u v A R : ℝ) : Prop where
  ref : 0 ≤ R ∧ R ≤ 1
  weight : 0 ≤ A ∧ A ≤ R
  close : |R-v| ≤ tolerance b
  below : R ≤ 4*(v+tolerance b)
  small : A ≤ 4*u*(v+tolerance b)
  signed : A-(1+c)*u*R ≤ u*(-c*v+2*tolerance b)

lemma cap_bound {a r : ℝ} (hb : 100 ≤ b) (hc : 0 < c) (hc' : c ≤ 1)
    (hu : exp (-scalarCost b) ≤ u) (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ a ∧ a ≤ r)
    (hv : 0 ≤ v) (hd : a-u*r ≤ exp (-(scalarCost b ^ 15))) (ht : |r-v| ≤ tolerance b) :
    Caps b c u v a r := by
  have hp := ((exp_pos _).trans_le hu).le
  have he : 0 ≤ tolerance b := (exp_pos _).le
  obtain ⟨ha,ha'⟩ := abs_le.mp ht
  refine ⟨hr,hs,ht,by linarith only [hv,he,ha'],?_,?_⟩
  · linarith only [hd,slice_error hb hu,mul_le_mul_of_nonneg_left ha' hp,
      mul_nonneg hp hv,mul_nonneg hp he]
  linarith only [hd,slice_error hb hu,mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le hp),
    mul_le_mul_of_nonneg_right hc' (mul_nonneg hp he)]

lemma Prepared.means (h : Prepared I b u s r) (hv : Physical I b V)
    (hn : (fiber V.box D p).Nonempty) :
    0 ≤ mean V s D p ∧ mean V s D p ≤ mean V r D p ∧ mean V r D p ≤ 1 := by
  have he (x) (hx : x ∈ fiber V.box D p) := h.cap (V.point x) (hv.sub (by
    rw [← V.image_point]
    exact mem_image_of_mem _ (mem_fiber.mp hx).1))
  exact ⟨avg.nonneg fun x hx => (he x hx).1,avg.mono fun x hx => (he x hx).2.1,
    avg.bound hn fun x hx => (he x hx).2.2⟩

theorem Prepared.leaf (h : Prepared I b u s r) (hv : Physical I b V)
    (hb : 100 ≤ b) (hc : 0 < c) (hc' : c ≤ 1) (hu : exp (-scalarCost b) ≤ u)
    (hr : Regular V.box (refScale b) ask (fun z => r (V.point z)) D o) :
    Caps b c u (mean V r D o) (mean V s D o) (mean V r D o) ∧
    ∀ q, Allowed (refScale b) ask D q → ∀ p, Matches D p o →
      Caps b c u (mean V r D o) (mean V s (D*q) p) (mean V r (D*q) p) := by
  obtain ⟨ha,ha',hh⟩ := h.means hv hr.here
  have he := ha.trans ha'
  constructor
  · exact cap_bound hb hc hc' hu ⟨he,hh⟩ ⟨ha,ha'⟩ he
      (h.dominates V hv _ hr.positive hr.cost o)
      (by rw [sub_self,abs_zero]; exact (exp_pos _).le)
  intro q hq p hp
  obtain ⟨hk,hn,ht⟩ := hr.all q hq p hp
  obtain ⟨hs,hs',hh'⟩ := h.means hv hn
  exact cap_bound hb hc hc' hu ⟨hs.trans hs',hh'⟩ ⟨hs,hs'⟩ he
    (h.dominates V hv _ (Nat.mul_pos hr.positive hq.1) hk p) (ht.trans (error_room hb))

end DF
end FourTerm
