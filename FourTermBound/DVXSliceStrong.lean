module

public import FourTermBound.DVXSlicePhase
public import FourTermBound.DVXPieceModel
public import FourTermBound.DVDHCount

@[expose] public section

/-!
# A strong phase for every important row of a window

Written by Claude (step C6 for `SampleContacts`; DS section 4, from formula
(6) to formula (7), at one sample). The pieces of the slice files are put
together. Take a window, a weight that is a function of the site, and for
every key of Astra's menu the partner frequencies of its site function at
this sample (`PieceModel`). Then every important row `u` of the window has
one frozen value `w`, one key and one frequency `ξ` of the key's list such
that the phase

  v ↦ ξ . site(v, w) + (row value of u at the stacked variable at (v, w))

is strong on the box of the kept indices in the sense of Astra's
`Phase.Strong`. This phase is affine in `v`, so `Phase.parts` applies to it.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Groups DI.Sample

variable {n m m' d k : ℕ} {I : Box} {H₀ : AddSubgroup (Vec k)}

lemma cavg_const_mul {α : Type} (s : Finset α) (c : ℂ) (G : α → ℂ) :
    cavg s (fun y => c * G y) = c * cavg s G := by
  unfold cavg
  rw [← Finset.mul_sum,mul_div_assoc]

/-- The site function of a key of the menu, with the weight `a₁`. -/
def keyFun (F : Test d k) (Hh : ℝ) (gs : Orbit n d k) (a₁ : Pt n → ℝ)
    (j : DN.Menu.Key d k) : Pt n → ℂ :=
  fun x => ((a₁ x * (DH.placed F Hh j gs).test F x : ℝ) : ℂ)

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin I.n) (V : Progressions I.n) {g : Orbit I.n d k}
  {Φ : AffSite n I.n}
  (T₀ : DH.Top F H₀ (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {b Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)

/-- DS section 4, (6) to (7), at one sample: every important row of the
window has a strong phase with one partner frequency of one key. -/
theorem window_strong {Hh bm rm b₀ bs Cw ε Ls : ℝ} {M : ℕ}
    (hh : DN.Menu.Budget bm Hh rm) (hbm : b ≤ bm) (hn : (m:ℝ) ≤ bm)
    (htiny : DI.threshold bm ≤ Signal.tiny (12*Bd) (d + k * (m' + 1))/2)
    (h8 : 8*(L + Lz) ≤ Bd) (hH : 8*Bd ≤ Hh)
    (hV : DI.Slice b₀ I V)
    (hfro : ∀ t : Fin m', (I.H (σ (Fin.natAdd m t)) : ℝ) ≤ exp bs)
    (hbs : b₀ + rm ≤ bs)
    {a₁ : Pt n → ℝ} (ha : ∀ x, |a₁ x| ≤ 1)
    {NN : DN.Menu.Key d k → ℕ} {ξ : ∀ j, Fin (NN j) → Fin n → ℝ}
    {qq : ∀ j, Fin (NN j) → ℕ}
    (hmod : ∀ j ∈ DN.Menu.keys d k Hh,
      PieceModel I Φ.eval (keyFun F Hh gs a₁ j) bs Cw ε (ξ j) (qq j))
    (hq : ∀ j i, 0 < qq j i ∧ qq j i ≤ M) (hM : 100 ≤ M)
    (hC : 0 < Cw) (hε : ε ≤ DI.threshold bm/8)
    (hloss : (I.n:ℝ)/M + Cw * (16 * I.n / M) ≤ DI.threshold bm/(16*Cw))
    (hLs : exp (-Ls) ≤ DI.threshold bm/(16*Cw)) (hc : exp rm * (M:ℝ)^4 ≤ exp Ls)
    {u : Pt (d + k * (m' + 1))}
    (hu : u ∈ Signal.Selection.rowsAt
      (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
      (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)) :
    ∃ w ∈ (Groups.tail (restrict V σ)).support, ∃ j ∈ DN.Menu.keys d k Hh,
      ∃ i : Fin (NN j), Phase.Strong (Groups.head (restrict V σ)).box Ls
        (fun v => ∑ t, ξ j i t * (Φ.eval (slicePoint V σ v w) t : ℝ) +
          rowValue u (windowVar σ V T₀ (slicePoint V σ v w))) := by
  obtain ⟨w,hw,o,ho,hδ⟩ := window_probe σ V T₀ hb hf hl hk hz hL hLz hL1 hdim hh hbm hn
    htiny h8 hH (a:=fun y => a₁ (Φ.eval y)) (fun y => ha _) hu
  have hkey : o.1 ∈ DN.Menu.keys d k Hh := (mem_product.mp ho).1
  have hfit : DI.Slice rm (Groups.head (restrict V σ)).box o.2 :=
    DH.option_fits hh (DH.whole_slice hh.big _) ho
  obtain ⟨χ,κ,hχ,hκ,hχe⟩ := window_phase σ V T₀ u hw
  have hslice : DI.Slice bs I (liftPart V σ o.2 w) :=
    liftPart_slice V σ hV hfit hw hfro hbs
  have hthr : 0 < DI.threshold bm := by
    unfold DI.threshold
    exact exp_pos _
  have e : ‖cavg (liftPart V σ o.2 w).support
      (fun z => keyFun F Hh gs a₁ o.1 (Φ.eval z) * χ z)‖ =
      ‖cavg o.2.support (fun y =>
        ((a₁ (Φ.eval (slicePoint V σ y w)) *
          (DH.placed F Hh o.1 gs).test F (site (slicePath σ V Φ w) y) : ℝ) : ℂ) *
        wave (rowValue u (windowVar σ V T₀ (slicePoint V σ y w))))‖ := by
    rw [cavg_liftPart]
    have e1 : cavg o.2.support (fun y =>
        keyFun F Hh gs a₁ o.1 (Φ.eval (slicePoint V σ y w)) * χ (slicePoint V σ y w)) =
        cavg o.2.support (fun y => κ *
          (((a₁ (Φ.eval (slicePoint V σ y w)) *
            (DH.placed F Hh o.1 gs).test F (site (slicePath σ V Φ w) y) : ℝ) : ℂ) *
          wave (rowValue u (windowVar σ V T₀ (slicePoint V σ y w))))) := by
      apply cavg.congr
      intro y hy
      rw [hχe y (hfit.subset hy),site_slicePath]
      simp only [keyFun]
      ring
    show ‖cavg o.2.support (fun y =>
      keyFun F Hh gs a₁ o.1 (Φ.eval (slicePoint V σ y w)) * χ (slicePoint V σ y w))‖ = _
    rw [e1,cavg_const_mul,norm_mul,hκ,one_mul]
  have hX : DI.threshold bm/4 ≤ ‖cavg (liftPart V σ o.2 w).support
      (fun z => keyFun F Hh gs a₁ o.1 (Φ.eval z) * χ z)‖ := by
    rw [e]
    exact hδ
  obtain ⟨i,hi⟩ := hmod o.1 hkey _ hslice χ hχ (by linarith only [hε,hX,hthr])
  have ht2 : DI.threshold bm/8/Cw = 2 * (DI.threshold bm/(16*Cw)) := by ring
  have hlow : 2 * (DI.threshold bm/(16*Cw)) ≤
      (‖cavg (liftPart V σ o.2 w).support
        (fun z => keyFun F Hh gs a₁ o.1 (Φ.eval z) * χ z)‖ - ε)/Cw := by
    rw [← ht2]
    exact div_le_div_of_nonneg_right (by linarith only [hε,hX]) hC.le
  have ht : 0 < DI.threshold bm/(16*Cw) := div_pos hthr (by linarith only [hC])
  obtain ⟨x,hx,hpiece⟩ := hi M
    (Parts.plan (liftPart V σ o.2 w) (hq o.1 i).1 hM (hq o.1 i).2)
    (by linarith only [hloss,hlow,ht])
  refine ⟨w,hw,o.1,hkey,i,?_⟩
  exact piece_strong V σ o.2 w
    (Parts.plan (liftPart V σ o.2 w) (hq o.1 i).1 hM (hq o.1 i).2) hx hfit hc
    (fun z => ∑ t, ξ o.1 i t * (Φ.eval z t : ℝ)) χ
    (fun v => rowValue u (windowVar σ V T₀ (slicePoint V σ v w))) κ hκ hχe
    (by linarith only [hLs,hloss,hlow,hpiece])

end window

end DX
end FourTerm
