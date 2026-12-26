module

public import FourTermBound.DVXWindowContact
public import FourTermBound.DVRowHeights

@[expose] public section

/-!
# The pivot rows of a window and their partners, at one sample

Written by Claude (step C6 for `SampleContacts`; DS section 4, "Choose a
row basis spanning all the rows of significant pairs on the path ... Write Ξ
for the matrix of these selected spatial frequencies"). Astra's
`Signal.significant` chooses a frame of pivot rows among the important rows
of the window, of bounded height. Each pivot row is an important row, so
`window_strong` gives it a frozen value, a key of the menu and a partner
frequency from the key's list for which the affine phase `rowAffine` is
strong; Astra's `Phase.parts` then splits the slopes of all pivot rows.
Together with `window_contact` this is DS section 4 at one sample, for
given models (`PieceModel`) of the menu functions.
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

/-- `window_strong` for the affine phase `rowAffine`. -/
theorem window_strong_affine {Hh bm rm b₀ bs Cw ε Ls : ℝ} {M : ℕ}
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
        (rowAffine σ V T₀ u (ξ j i) w) := by
  obtain ⟨w,hw,j,hj,i,hs⟩ := window_strong σ V T₀ hb hf hl hk hz hL hLz hL1 hdim hh hbm hn
    htiny h8 hH hV hfro hbs ha hmod hq hM hC hε hloss hLs hc hu
  exact ⟨w,hw,j,hj,i,strong_congr (fun v hv => rowAffine_eq σ V T₀ u (ξ j i) hw hv) hs⟩

/-- DS section 4 at one sample: a frame of pivot rows of bounded height, a
partner frequency from the list of one key and a frozen value for every
pivot row, and Astra's splitting of the slopes of all pivot rows. -/
theorem window_pivots {Hh bm rm b₀ bs Cw ε Ls : ℝ} {M : ℕ}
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
    (hLs0 : 0 ≤ Ls) :
    ∃ S : DK.Frame (d + k * (m' + 1)),
      Signal.Selection.Basis (Signal.Selection.rowsAt
        (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
        (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)) S ∧
      S.good (11 * (12*Bd)) ∧
      ∃ (ξ₁ : Fin (d + k * (m' + 1)) → Fin n → ℝ) (wf : Fin (d + k * (m' + 1)) → Pt m'),
        (∀ j, j ∉ S.free → wf j ∈ (Groups.tail (restrict V σ)).support ∧
          ∃ key ∈ DN.Menu.keys d k Hh, ∃ i : Fin (NN key), ξ₁ j = ξ key i) ∧
        Nonempty (∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls
          (rowEquation σ V T₀ S ξ₁ wf j)) := by
  obtain ⟨S,hS,hgood⟩ := Signal.Selection.significant
    (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
    (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)
  have hfj (j : Fin (d + k * (m' + 1))) : ∃ (ξj : Fin n → ℝ) (wj : Pt m'), j ∉ S.free →
      (wj ∈ (Groups.tail (restrict V σ)).support ∧
        ∃ key ∈ DN.Menu.keys d k Hh, ∃ i : Fin (NN key), ξj = ξ key i) ∧
      Phase.Strong (Groups.head (restrict V σ)).box Ls
        (rowAffine σ V T₀ (S.M j) ξj wj) := by
    by_cases hj : j ∈ S.free
    · exact ⟨0,0,fun hn' => (hn' hj).elim⟩
    · obtain ⟨w,hw,key,hkey,i,hs⟩ := window_strong_affine σ V T₀ hb hf hl hk hz hL hLz hL1
        hdim hh hbm hn htiny h8 hH hV hfro hbs ha hmod hq hM hC hε hloss hLs hc
        (u:=S.M j) (hS.uses.2 j hj)
      exact ⟨ξ key i,w,fun _ => ⟨⟨hw,key,hkey,i,rfl⟩,hs⟩⟩
  choose ξ₁ wf hprop using hfj
  exact ⟨S,hS,hgood,ξ₁,wf,fun j hj => (hprop j hj).1,
    rowEquation_parts σ V T₀ S ξ₁ wf hLs0 (fun j hj => (hprop j hj).2)⟩

end window

end DX
end FourTerm
