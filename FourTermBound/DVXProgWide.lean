module

public import FourTermBound.DVProgTest
public import FourTermBound.DVProgTransfer
public import FourTermBound.DVXTile

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

/-- The form of `inside` that names the point: where the window is not
zero at the index `p`, the point of the progression is the argument of
`p`. -/
lemma inside_arg (h : Full (boxMat I V) (weight I M) Y ω (depth b))
    (hp : window I V M Y b (lift I V Y c x-asReal p) ≠ 0) :
    arg d I.n Y p ∈ box M (1+slack b) ∧ pad I x = point I V c (arg d I.n Y p) := by
  have he := cut_support h.scale hp
  rw [moved h] at he
  have ht := horizontal he
  rw [shift_left] at ht
  exact ⟨ht,shift_right _ (vertical he (by linarith only [slack_le b]))⟩

/-- The window of a progression read on the integer points: the value of
the window at the one index where it is not zero. -/
def veil (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (Y : Table (d+I.n)) (b : ℝ) (c x : Pt I.n) : ℝ :=
  if h : Tile.active (window I V M Y b) (lift I V Y c x) then
    window I V M Y b (lift I V Y c x - asReal h.choose) else 0

/-- Tests of a good progression for wide pulses, in window form. There is
one function `w` with values in `[0,1]`, equal to one on the points of the
progression, such that for every wide pulse and every quadratic polynomial
there is a test equal to `w` times the pulse of the polynomial on the
slightly larger box and equal to zero elsewhere. The function `w` does not
depend on the pulse or on the polynomial. -/
theorem Good.wide_test (h : Good I V M b) (c : Pt I.n) :
    ∃ w : Pt I.n → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x v, v ∈ box M 1 → pad I x = point I V c v → w x = 1) ∧
      ∀ (K κ : ℝ) (P : Tile.Wide K) (Q : Quad d), 0 ≤ K → 0 ≤ κ → K ≤ exp κ →
        ∃ (F : Test ((d+I.n)+(d+I.n)) 1) (g : Orbit I.n ((d+I.n)+(d+I.n)) 1),
          Data F (4*b^185+κ) ∧
          (∀ x v, v ∈ box M (1+slack b) → pad I x = point I V c v →
            g.test F x = w x * P.read (Q.eval v)) ∧
          (∀ x, (∀ v ∈ box M (1+slack b), pad I x ≠ point I V c v) → g.test F x = 0) := by
  obtain ⟨Y,ω,hf⟩ := h.basis
  have ha := affine I V Y c
  have hw : Tile.Window (window I V M Y b) (b^185) :=
    hf.window h.large h.dim h.ratio
  have hp1 : 1 ≤ b := by linarith only [h.large]
  have hb : 100 ≤ b^185 := h.large.trans (le_self_pow₀ hp1 (by decide))
  have hd : ((d+I.n:ℕ):ℝ) ≤ b^185 := h.dim.trans (pow_le_pow_right₀ hp1 (by decide))
  refine ⟨veil I V M Y b c,fun x => ?_,fun x v hv he => ?_,fun K κ P Q hK hκ hKκ => ?_⟩
  · unfold veil
    split
    · exact hw.cap _
    · norm_num
  · obtain ⟨p,hp,-⟩ := active hf hv he
    have hne : window I V M Y b (lift I V Y c x-asReal p) ≠ 0 := hp.trans_ne one_ne_zero
    have hact : Tile.active (window I V M Y b) (lift I V Y c x) := ⟨p,hne⟩
    have hv0 : veil I V M Y b c x =
        window I V M Y b (lift I V Y c x - asReal hact.choose) := dite_eq_left hact
    rw [hv0,hw.unique _ _ _ hact.choose_spec hne,hp]
  · obtain ⟨Q',hq⟩ := arg_quad Q Y
    refine ⟨Tile.wtest (Tile.corr Q') P hw,Tile.orbit Q' ha,
      Tile.wdata P hK hκ hKκ hb hd hw (Tile.tame Q' hb hd (fun _ => hf.support h.large h.dim)),
      fun x v hv he => ?_,fun x hx => ?_⟩
    · by_cases hact : Tile.active (window I V M Y b) (lift I V Y c x)
      · have hne := hact.choose_spec
        obtain ⟨hin,hpt⟩ := inside_arg hf hne
        have hv' : arg d I.n Y hact.choose = v :=
          (h.proper.image (by linarith only [slack_le b] : 1+slack b ≤ 8) c) hin hv
            (hpt.symm.trans he)
        have e : Q'.eval hact.choose = Q.eval (arg d I.n Y hact.choose) := hq _
        have hv0 : veil I V M Y b c x =
            window I V M Y b (lift I V Y c x - asReal hact.choose) := dite_eq_left hact
        rw [Tile.wat_index Q' ha P hw x hne,e,hv',hv0]
      · have hv0 : veil I V M Y b c x = 0 := dite_eq_right hact
        rw [Tile.woutside Q' ha P hw x (fun p => by_contra fun hp => hact ⟨p,hp⟩),hv0,zero_mul]
    · apply Tile.woutside
      intro p
      by_contra hp
      obtain ⟨hin,hpt⟩ := inside_arg hf hp
      exact hx _ hin hpt

end DG.Progression
end FourTerm
