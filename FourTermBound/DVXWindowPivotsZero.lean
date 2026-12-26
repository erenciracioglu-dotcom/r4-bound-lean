module

public import FourTermBound.DVXWindowPivots

@[expose] public section

/-!
# The pivot rows of a window, with the partner frequencies of the free rows set to zero

Written by Claude (step C7 for `SampleContacts`, towards the list of middle
maps). `window_pivots` of step C6 chooses a partner frequency for every row
of the pivot frame, but says nothing about the rows that are not pivots (the
free rows of the frame). The middle factor of a window depends on the
partner frequencies of all rows, so for the list of middle maps they have
to range over a counted set. `window_pivots_zero` is `window_pivots` with
one more conclusion: the partner frequency of a free row is zero. So every
partner frequency is zero or one of the listed frequencies of a key.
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

/-- `window_pivots` with the partner frequencies of the free rows equal to
zero. -/
theorem window_pivots_zero {Hh bm rm b₀ bs Cw ε Ls : ℝ} {M : ℕ}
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
        (∀ j, j ∈ S.free → ξ₁ j = 0) ∧
        (∀ j, j ∉ S.free → wf j ∈ (Groups.tail (restrict V σ)).support ∧
          ∃ key ∈ DN.Menu.keys d k Hh, ∃ i : Fin (NN key), ξ₁ j = ξ key i) ∧
        Nonempty (∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls
          (rowEquation σ V T₀ S ξ₁ wf j)) := by
  obtain ⟨S,hS,hgood⟩ := Signal.Selection.significant
    (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).test
    (fun y => a₁ (Φ.eval y)) (windowVar σ V T₀)
  have hfj (j : Fin (d + k * (m' + 1))) : ∃ (ξj : Fin n → ℝ) (wj : Pt m'),
      (j ∈ S.free → ξj = 0) ∧ (j ∉ S.free →
        (wj ∈ (Groups.tail (restrict V σ)).support ∧
          ∃ key ∈ DN.Menu.keys d k Hh, ∃ i : Fin (NN key), ξj = ξ key i) ∧
        Phase.Strong (Groups.head (restrict V σ)).box Ls
          (rowAffine σ V T₀ (S.M j) ξj wj)) := by
    by_cases hj : j ∈ S.free
    · exact ⟨0,0,fun _ => rfl,fun hn' => (hn' hj).elim⟩
    · obtain ⟨w,hw,key,hkey,i,hs⟩ := window_strong_affine σ V T₀ hb hf hl hk hz hL hLz hL1
        hdim hh hbm hn htiny h8 hH hV hfro hbs ha hmod hq hM hC hε hloss hLs hc
        (u:=S.M j) (hS.uses.2 j hj)
      exact ⟨ξ key i,w,fun h' => (hj h').elim,fun _ => ⟨⟨hw,key,hkey,i,rfl⟩,hs⟩⟩
  choose ξ₁ wf hfree hprop using hfj
  exact ⟨S,hS,hgood,ξ₁,wf,hfree,fun j hj => (hprop j hj).1,
    rowEquation_parts σ V T₀ S ξ₁ wf hLs0 (fun j hj => (hprop j hj).2)⟩

end window

end DX
end FourTerm
