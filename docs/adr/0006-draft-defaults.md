# 6. Draft defaults for the spec's open decisions

Date: 2026-12-15 · Status: partly accepted — the owner settled the license and npm publishing on
2026-12-15; the other rows still need an answer before milestone 1 ends

| Decision | Default taken | Note |
| --- | --- | --- |
| License | **Accepted:** Apache-2.0, matching code-proof | Decided by the owner |
| Publishing to npm | **Accepted:** not for now | The plugin and the action run Leadline from this repository; packages stay `private` |
| Owner and home organization | Not set | Releasing work built for an employer needs its open-source approval |
| Which functions need rules | Only tagged ones (`policy.scope: "tagged"`) | `"exported"` is rejected by the config decoder until it is built |
| Default mode | Advisory | Enforced after a pilot |
| Precondition syntax | `Assumes:` lines in the rule description | `Background:` steps are the alternative |
| Evidence location | In the repository | An artifact store for large repos is the alternative |
| Flight lane support | After 1.0 | `lane` is already a manifest field, so no format change is needed |
| Config file name | `leadline.json` | The spec does not name it |
