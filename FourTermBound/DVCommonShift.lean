module

public import FourTermBound.DVPairScales
public import FourTermBound.DVTagSelect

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

variable {P : Pivots a k} {i : Fin a}

structure Pair (d : ℕ) where
  t : ℤ
  h : ℕ
  first : Pt d
  last : Pt d

def Pair.start (K : Pair d) (R : Blocks n a l) (i : Fin a) := K.t • axis (R.r i)
def Pair.stop (K : Pair d) (R : Blocks n a l) (i : Fin a) := (K.t+K.h) • axis (R.r i)

def difference (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (K : Pair d) (u : Pt k) (ν : Vec a) (i : Fin a) (x : Pt n) :=
  phase R U g F u ν (K.stop R i) K.last x - phase R U g F u ν (K.start R i) K.first x

structure Common (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (P : Pivots a k) (b : ℝ) (i : Fin a) (K : Pair d) : Prop where
  positive : 0 < K.h
  base : |(K.t:ℝ)| ≤ exp (b^31)
  length : (K.h:ℝ) ≤ exp (b^31)
  start : Bounded (rem (U.reindex g) (K.start R i) K.first) (tiny (b^24))
  stop : Bounded (rem (U.reindex g) (K.stop R i) K.last) (tiny (b^24))
  controls : ∀ j x, twice U.box x →
    |residual (difference R U F g K (P.row j) (P.ν j) i x)| ≤ exp (-(10*b^24))

theorem Spans.common (hp : Spans R U F g b (b^12) P) (h : Input C b R U F N)
    (hb : 100 ≤ b) (i : Fin a) :
    ∃ K, Common R U F g P b i K := by
  have hu : 1 ≤ b := by linarith only [hb]
  have hl : runLength b ≤ U.len (R.r i) :=
    Nat.cast_le.mp ((length_hi hb).trans
      ((exp_monotone (pow_le_pow_right₀ hu (by decide : 31 ≤ 100))).trans (linear_long h hb i)))
  obtain ⟨t₀,ht₀,S,hS,hne,hc,p,v,hv⟩ := hp.along_pack h (size12 hb)
    (pow_le_pow_right₀ hu (by decide : 12 ≤ 24)) (length_pos b) hl
  let D := fun t => along (R.r i) t - along (R.r i) t₀
  let f := fun j t => phase R U g F (P.row j) (P.ν j) (D t) (p t)
  have hw := le_self_pow₀ hu (by decide : (24:ℕ) ≠ 0)
  obtain ⟨W,hW,_,hc',hw'⟩ := all_tags (I:=U.box) (f:=f) (v:=v)
    (hb.trans hw) (power_step hb (by decide : 12 < 24)) (h.n_le.trans hw) hne
    (fun _ _ => phase_affine _ _ _ _ _ _ _ _) (fun j t ht => (hv t ht).2 j)
  obtain ⟨s,hs,t,ht,hst⟩ := two_indices (losses h hb) hc hc'
  let K : Pair d := ⟨(t:ℤ)-t₀,s-t,p t,p s⟩
  have he : K.start R i = D t := (along_diff _ _ _).symm
  have he' : K.stop R i = D s := by
    rw [show D s = _ from along_diff _ _ _,Pair.stop]
    congr 1
    change (t:ℤ) - t₀ + ((s-t:ℕ):ℤ) = _
    omega
  have hs' := mem_range.mp (hS (hW hs))
  have ht' := mem_range.mp (hS (hW ht))
  have ht₀' := mem_range.mp ht₀
  refine ⟨K,Nat.sub_pos_of_lt hst,?_,?_,?_,?_,?_⟩
  · apply le_trans _ (length_hi hb)
    change |(((t:ℤ)-t₀:ℤ):ℝ)| ≤ _
    exact_mod_cast (show |(t:ℤ)-t₀| ≤ (runLength b:ℤ) by rw [abs_le]; omega)
  · exact (Nat.cast_le.mpr (show s-t ≤ runLength b by omega)).trans (length_hi hb)
  · rw [he]
    exact (hv _ (hW ht)).1
  · rw [he']
    exact (hv _ (hW hs)).1
  · intro j x hx
    rw [difference,he,he']
    exact hw' j s hs t ht x hx

end DJ
end FourTerm
