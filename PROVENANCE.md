# H2 attribution and verification

The GitHub account ZJU-LAPUTA signed a record for the Lean proof archive of
the eventual weighted bound in `TwinPrimes.twin_primes.R2.H2`. Its coefficient is
1/4. The archive and its verification logs are available in this repository.
The project used AI coding agents and Lean 4.33.1. The original reduction is
credited to Rahul Deora (@bluesky314). Individual upstream modules, revisions,
and notices are listed in `sources.json` and `notices/`.

The SHA-256 of `H2-modular-proof.zip` is
`65b9ecea9602a2f7b2b9bac7e202c6d2e86022333a42a2878a36c9be7ae925b8`.
The account published this digest in [the project issue](https://github.com/lefttosolve2/open-math-agents/issues/186879).
Left to Solve issued official [submission receipts 15130 and 15131](https://lefttosolve.com/api/submissions/a853f92d84239c68ff58a8ac)
for the corrected numerical proof and its R2 reduction.

## Independent timestamps

The [evidence package](provenance/H2-priority-evidence.zip) contains the signed
account statement, its SSH signature, the signing public keys, and the
timestamp replies. The SHA-256 of the timestamped `H2-signed-record.zip` is
`357d257a093263f5af49624dd8a20e6d2d92831923d8e5e6d9b45495887abf06`.

| Service | Recorded time (UTC) | Evidence |
| --- | --- | --- |
| DigiCert | 2026-12-04 01:58:24 | RFC 3161 response and query |
| FreeTSA | 2026-12-04 01:58:25 | RFC 3161 response, query and certificate chain |
| Sigstore Rekor | 2026-12-04 01:58:25 | [Public log entry](https://rekor.sigstore.dev/api/v1/log/entries/108e9186e8c5677a72649aa23098c18c944b5f95aa61038f3f8c9f8db8b661183dd974d572625fb6) |

The included OpenTimestamps calendar receipt can be upgraded using the OpenTimestamps client.

## Verify

Run these commands from the extracted evidence package on a system with
OpenSSH and OpenSSL. The final command uses the Debian/Ubuntu system CA bundle.

```sh
ssh-keygen -Y verify -f allowed_signers -I ZJU-LAPUTA -n h2-archive-provenance -s statement.json.sig < statement.json
sha256sum H2-signed-record.zip
openssl ts -verify -data H2-signed-record.zip -in freetsa.tsr -CAfile freetsa-ca.pem -untrusted freetsa-tsa.crt
openssl ts -verify -data H2-signed-record.zip -in digicert.tsr -CAfile /etc/ssl/certs/ca-certificates.crt
```

Independently hash the proof archive and compare it with the SHA-256 in the
signed statement. The repository README gives the Lean build and replay commands.

## License

Original project code and submission sources are released under the
[Apache License 2.0](LICENSE). Third-party material carries its original
licenses and attribution. See [upstream notices](notices/) and `sources.json`.
