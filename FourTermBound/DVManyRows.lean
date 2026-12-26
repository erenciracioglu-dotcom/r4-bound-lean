module

public import FourTermBound.DVEliminate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {P : Pivots a k} {u c : Pt k} {ν : Vec a} {r w : ℝ}

def along (i : Fin n) (t : ℕ) : Pt n := (t:ℤ) • axis i

lemma along_diff (i : Fin n) (t t₀ : ℕ) :
    along i t - along i t₀ = ((t:ℤ)-t₀) • axis i := (sub_smul _ _ _).symm

lemma along_fit {X : ℕ} {i : Fin n} (hx : X ≤ U.len i)
    (t : ℕ) (ht : t ∈ range X) (t₀ : ℕ) (ht₀ : t₀ ∈ range X) :
    Fits U.box (along i t - along i t₀) := by
  intro j
  rw [along_diff,Pi.smul_apply,zsmul_eq_mul]
  change _ ≤ (U.len j:ℤ)
  by_cases e : j = i
  · subst j
    rw [mem_range] at ht ht₀
    simp [axis,abs_le]
    omega
  · simp [axis,e]

lemma along_self (i : Fin n) (t t₀ : ℕ) :
    ((along i t - along i t₀) i:ℝ) = (t:ℝ)-t₀ := by
  rw [along_diff,Pi.smul_apply,zsmul_eq_mul]
  simp [axis]

def packLoss (d k : ℕ) (r w : ℝ) := d*(21*w) + k*(10*r)

lemma Spans.along_pack {X : ℕ} {i : Fin n}
    (hp : Spans R U F g b r P) (h : Input C b R U F N) (hr : b^10 ≤ r) (hw : r ≤ w)
    (hx : 0 < X) (hs : X ≤ U.len i) :
    ∃ (t₀ : ℕ), t₀ ∈ range X ∧ ∃ S ⊆ range X, S.Nonempty ∧
      (X:ℝ) ≤ exp (packLoss d k r w) * S.card ∧
      ∃ (p : ℕ → Pt d) (v : Fin k → Vec n), ∀ t ∈ S,
        Bounded (rem (U.reindex g) (along i t - along i t₀) (p t)) (tiny w) ∧
        Tracks R U F g P r v (along i t - along i t₀) (p t) := by
  have hn := nonempty_range_iff.mpr hx.ne'
  obtain ⟨t₀,ht₀,V,hV,hv,he,p,hp'⟩ := horizontal_cell (U.reindex g) hn (along i)
    ((h.r_size hr).1.trans hw)
  let D (t : ℕ) := along i t - along i t₀
  obtain ⟨S,hS,hne,hc,v,ht⟩ := hp.pack (p:=p) (D:=D) h hr hw hv
    (fun t h => along_fit hs t (hV h) t₀ ht₀) hp'
  refine ⟨t₀,ht₀,S,hS.trans hV,hne,?_,p,v,fun t h => ⟨hp' t (hS h),ht t h⟩⟩
  rw [card_range] at he
  rw [packLoss,exp_add,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)

theorem Spans.hits (hp : Spans R U F g b r P) (h : Input C b R U F N) (hr : b^10 ≤ r)
    (ho : Observed R U F g b r u ν) (i : Fin a) (j : Fin l) :
    ∃ W ⊆ range (U.len (R.x i j)),
      (U.len (R.x i j):ℝ) ≤ exp (packLoss d k r r + 10*r) * W.card ∧
      ∃ τ : ℝ, ∀ t ∈ W, U.len (R.y i j) *
        |residual (t*mixedFreq P U u ν i+τ)| ≤ exp (12*r) := by
  obtain ⟨c,hc,he⟩ := hp.covers _ _ ho
  obtain ⟨t₀,ht₀,S,hS,hne,hs,p,v,ht⟩ := hp.along_pack (i:=R.x i j) h hr le_rfl
    (U.nonempty _) le_rfl
  let D (t : ℕ) := along (R.x i j) t - along (R.x i j) t₀
  obtain ⟨W,hW,_,hw,z,hz⟩ := ho.pack (p:=p) (D:=D) h hr le_rfl hne
    (fun t hx => along_fit (U:=U) (i:=R.x i j) le_rfl t (hS hx) t₀ ht₀)
    (fun t hx => (ht t hx).1)
  let τ := rowValue c (fun s => v s (R.y i j)) - P.D*z (R.y i j) - t₀*mixedFreq P U u ν i
  refine ⟨W,hW.trans hS,?_,τ,?_⟩
  · rw [exp_add,mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hw (exp_pos _).le)
  · intro t htw
    have e := eliminate_y hp h hr hc he (ht t (hW htw)).2 (hz t htw) i j
    rw [along_self] at e
    unfold τ
    convert e using 4
    ring

end DJ
end FourTerm
