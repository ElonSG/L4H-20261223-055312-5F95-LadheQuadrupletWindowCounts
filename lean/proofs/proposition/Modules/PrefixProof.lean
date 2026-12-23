-- Adapted from the Lean proof posted by chronoai-shining in the topic's issue 2.
-- Keep the original count and exact rank argument. The certificate arrays use List.toArray.
import CertificateData

theorem complete_below_certificate {p : ℕ} (hp : quadStart p) (hb : p < 603011) : p ∈ certifiedStarts := by
  by_cases hs : p ≤ 5
  · rw [(small_start hs).mp hp]
    decide +kernel
  · have hw := quad_wheel hp (by omega)
    let k := p/30
    let b := k/100
    let i := k%100
    have hba : b<201 := by dsimp [b,k]; omega
    have hi : i<100 := by dsimp [i]; omega
    have he : 30*(100*b+i)+11 = p := by dsimp [b,i,k]; omega
    rw [←he] at hp ⊢
    exact checkedBlock_sound (checked_all _ hba) hi hp

theorem starts_filter_eq_of_le {p : ℕ} (hp : p≤603011) :
    (Finset.range p).filter quadStart = (certifiedStarts.toFinset.filter (· < p)) := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
  exact ⟨fun ⟨h,hs⟩ => ⟨complete_below_certificate hs (by omega),h⟩,
    fun ⟨hx,h⟩ => ⟨h,certifiedStarts_sound hx⟩⟩

theorem window_eq_of_le {p : ℕ} (hp : 2*(p+8)≤603011) :
    quadWindow p = (certifiedStarts.toFinset.filter fun q => p+8<q ∧ q<2*(p+8)) := by
  rw [←computableWindow_eq]
  ext x
  simp only [computableWindow,Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
  exact ⟨fun ⟨ha,hb,hc⟩ => ⟨complete_below_certificate hc (by omega),hb,ha⟩,
    fun ⟨hm,hb,ha⟩ => ⟨ha,hb,certifiedStarts_sound hm⟩⟩

def resultAt (p : ℕ) : ℕ := (certifiedStarts.filter fun q => decide (p+8<q ∧ q<2*(p+8))).length

theorem prefix_starts_nodup : certifiedStarts.Nodup := by decide +kernel

theorem result_matches_window {p : ℕ} (hp : 2*(p+8)≤603011) :
    (quadWindow p).card = resultAt p := by
  rw [window_eq_of_le hp]
  unfold resultAt
  have he : certifiedStarts.toFinset.filter (fun q => p+8<q ∧ q<2*(p+8)) =
      (certifiedStarts.filter fun q => decide (p+8<q ∧ q<2*(p+8))).toFinset := by
    ext x
    simp
  rw [he,List.toFinset_card_of_nodup (prefix_starts_nodup.filter _)]

def p71 : List ℕ := certifiedStarts.take 71

def leqBefore (p : ℕ) : Nat := (certifiedStarts.filter (fun q => decide (q<p))).length

theorem at_from_certificate (n p : ℕ) (hn : 1≤n) (hp : p ∈ certifiedStarts) (hb : p≤603011)
    (h : leqBefore p = n-1) : quadAt n = p := by
  apply at_of_start_count hn (certifiedStarts_sound hp)
  rw [starts_filter_eq_of_le hb]
  unfold leqBefore at h
  have he : certifiedStarts.toFinset.filter (· < p) =
      (certifiedStarts.filter fun q => decide (q<p)).toFinset := by
    ext x
    simp
  rw [he,List.toFinset_card_of_nodup (prefix_starts_nodup.filter _),h]

theorem p71_validation :
    (List.range 71).all (fun k =>
      let p := p71.getD k 0
      decide (p ∈ certifiedStarts ∧ 2*(p+8)≤603011 ∧ leqBefore p = k)) = true := by
  decide +kernel

theorem p71_counts : (List.range 71).map (fun k => windowCount (k+1)) =
    [0,0,1,0,1,2,3,2,2,1,1,5,9,8,7,7,7,6,5,4,4,3,5,6,10,13,13,15,14,14,14,
     13,13,12,11,13,14,14,15,15,15,14,15,20,22,26,26,25,26,31,32,31,36,35,
     38,39,44,43,43,43,44,44,43,44,45,46,46,47,46,47,46] := by
  have h : (List.range 71).map (fun k => windowCount (k+1)) =
      (List.range 71).map (fun k => resultAt (p71.getD k 0)) := by
    apply List.map_congr_left
    intro k hk
    obtain ⟨hm,hb,hindex⟩ := of_decide_eq_true (List.all_eq_true.mp p71_validation k hk)
    have ha := at_from_certificate (k+1) (p71.getD k 0) (by omega) hm (by omega) (by simpa using hindex)
    unfold windowCount
    rw [ha,result_matches_window hb]
  rw [h]
  decide +kernel
